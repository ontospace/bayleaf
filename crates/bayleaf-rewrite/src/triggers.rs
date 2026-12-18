use std::collections::HashSet;
use std::fmt::Write as _;

use bayleaf_resolve::{
    LocalId, ResolvedProgram, SpecClauseHir, SpecKind, Ty, TypedAssignLhs, TypedAssignRhs,
    TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    TypedWitness, VarDeclHir,
};
use bayleaf_syntax::{BinOp, QuantKind, UnOp};

/// Split quantified conjunctions and synthesize SMT-LIB2 triggers where explicit ones are absent.
#[allow(clippy::too_many_lines)]
pub fn rewrite_quantifiers_and_triggers(prog: &mut ResolvedProgram) {
    for dt in &mut prog.datatypes {
        for ctor in &mut dt.ctors {
            for field in &mut ctor.params {
                if let Some(def) = &mut field.default {
                    rewrite_expr_quantifiers(def);
                }
            }
        }
    }
    for sub in &mut prog.subsets {
        rewrite_var_decl(&mut sub.binder);
        rewrite_expr_quantifiers(&mut sub.constraint);
        if let TypedWitness::Expr(w) = &mut sub.witness {
            rewrite_expr_quantifiers(w);
        }
    }
    for nt in &mut prog.newtypes {
        if let Some(binder) = &mut nt.binder {
            rewrite_var_decl(binder);
        }
        if let Some(constraint) = &mut nt.constraint {
            rewrite_expr_quantifiers(constraint);
        }
        if let TypedWitness::Expr(w) = &mut nt.witness {
            rewrite_expr_quantifiers(w);
        }
    }
    for c in &mut prog.consts {
        if let Some(init) = &mut c.init {
            rewrite_expr_quantifiers(init);
        }
    }
    for f in &mut prog.functions {
        if let Some(this_p) = &mut f.this_param {
            rewrite_var_decl(this_p);
        }
        for p in &mut f.params {
            rewrite_var_decl(p);
        }
        if let Some(ret) = &mut f.return_var {
            rewrite_var_decl(ret);
        }
        for req in &mut f.requires {
            rewrite_expr_quantifiers(&mut req.expr);
        }
        for ens in &mut f.ensures {
            rewrite_expr_quantifiers(&mut ens.expr);
        }
        for r in &mut f.reads {
            rewrite_expr_quantifiers(r);
        }
        for d in &mut f.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e);
            }
        }
        if let Some(body) = &mut f.body {
            rewrite_expr_quantifiers(body);
        }
        if let Some(stmts) = &mut f.by_method {
            rewrite_stmt_list(stmts);
        }
    }
    for m in &mut prog.methods {
        if let Some(this_p) = &mut m.this_param {
            rewrite_var_decl(this_p);
        }
        for p in &mut m.params {
            rewrite_var_decl(p);
        }
        for r in &mut m.returns {
            rewrite_var_decl(r);
        }
        for req in &mut m.requires {
            rewrite_expr_quantifiers(&mut req.expr);
        }
        for ens in &mut m.ensures {
            rewrite_expr_quantifiers(&mut ens.expr);
        }
        for r in &mut m.reads {
            rewrite_expr_quantifiers(r);
        }
        for md in &mut m.modifies {
            rewrite_expr_quantifiers(md);
        }
        for d in &mut m.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e);
            }
        }
        if let Some(body) = &mut m.body {
            rewrite_stmt_list(body);
        }
    }
}

fn rewrite_var_decl(v: &mut VarDeclHir) {
    if let Some(def) = &mut v.default {
        rewrite_expr_quantifiers(def);
    }
}

fn rewrite_pattern(pat: &mut TypedPattern) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => rewrite_var_decl(v),
        TypedPattern::Lit(e) => rewrite_expr_quantifiers(e),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                rewrite_pattern(a);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            rewrite_pattern(left);
            rewrite_pattern(right);
        }
    }
}

fn rewrite_assign_lhs(lhs: &mut TypedAssignLhs) {
    match lhs {
        TypedAssignLhs::Local(..) => {}
        TypedAssignLhs::Field { receiver, .. } => rewrite_expr_quantifiers(receiver),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            rewrite_expr_quantifiers(receiver);
            for i in indices {
                rewrite_expr_quantifiers(i);
            }
        }
    }
}

fn rewrite_stmt_list(stmts: &mut [TypedStmt]) {
    for s in stmts {
        rewrite_stmt(s);
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_stmt(stmt: &mut TypedStmt) {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => rewrite_stmt_list(xs),
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                rewrite_expr_quantifiers(&mut e.expr);
            }
            rewrite_stmt_list(body);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                rewrite_var_decl(v);
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            rewrite_expr_quantifiers(e);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => rewrite_expr_quantifiers(e),
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                rewrite_assign_lhs(l);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    rewrite_expr_quantifiers(e);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                rewrite_assign_lhs(l);
            }
            rewrite_expr_quantifiers(predicate);
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            outs,
            ..
        } => {
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r);
            }
            for a in args {
                rewrite_expr_quantifiers(a);
            }
            for o in outs {
                rewrite_assign_lhs(o);
            }
        }
        TypedStmtKind::ExprStmt(e) | TypedStmtKind::Assume { expr: e } => {
            rewrite_expr_quantifiers(e);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            rewrite_expr_quantifiers(expr);
            if let Some(blk) = by_block {
                rewrite_stmt_list(blk);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                rewrite_expr_quantifiers(c);
            }
            rewrite_stmt_list(then_branch);
            if let Some(el) = else_branch {
                rewrite_stmt(el);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                rewrite_expr_quantifiers(g);
                rewrite_stmt_list(b);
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
                rewrite_expr_quantifiers(c);
            }
            for i in invariants {
                rewrite_expr_quantifiers(&mut i.expr);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    rewrite_expr_quantifiers(e);
                }
            }
            for m in modifies {
                rewrite_expr_quantifiers(m);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b);
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            rewrite_var_decl(var);
            rewrite_expr_quantifiers(start);
            if let Some(e) = end {
                rewrite_expr_quantifiers(e);
            }
            for i in invariants {
                rewrite_expr_quantifiers(&mut i.expr);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    rewrite_expr_quantifiers(e);
                }
            }
            for m in modifies {
                rewrite_expr_quantifiers(m);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            rewrite_expr_quantifiers(scrutinee);
            for c in cases {
                rewrite_pattern(&mut c.pattern);
                rewrite_stmt_list(&mut c.body);
            }
        }
        TypedStmtKind::Calc { lines, .. } => {
            for l in lines {
                rewrite_expr_quantifiers(&mut l.expr);
                for h in &mut l.hints {
                    rewrite_stmt_list(h);
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders {
                rewrite_var_decl(b);
            }
            if let Some(r) = range {
                rewrite_expr_quantifiers(r);
            }
            for e in ensures {
                rewrite_expr_quantifiers(e);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            rewrite_expr_quantifiers(expr);
            if let Some(m) = msg {
                rewrite_expr_quantifiers(m);
            }
        }
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                rewrite_expr_quantifiers(v);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => rewrite_stmt(inner),
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_expr_quantifiers(expr: &mut TypedExpr) {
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => rewrite_expr_quantifiers(e),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            rewrite_expr_quantifiers(left);
            rewrite_expr_quantifiers(right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            rewrite_expr_quantifiers(first);
            for (_, r) in ops {
                rewrite_expr_quantifiers(r);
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
                rewrite_expr_quantifiers(x);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                rewrite_expr_quantifiers(k);
                rewrite_expr_quantifiers(v);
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
            for b in binders.iter_mut() {
                rewrite_var_decl(b);
            }
            if let Some(r) = range {
                rewrite_expr_quantifiers(r);
            }
            if let Some(t) = term {
                rewrite_expr_quantifiers(t);
            }
            if let Some(v) = map_val {
                rewrite_expr_quantifiers(v);
            }
            for tg in triggers.iter_mut() {
                for t in tg {
                    rewrite_expr_quantifiers(t);
                }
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
                if let Some(v) = map_val {
                    collect_trigger_candidates(v, &bound, &mut candidates);
                }
                triggers.extend(select_trigger_groups(&bound, &candidates));
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            rewrite_expr_quantifiers(receiver);
            for (_, v) in updates {
                rewrite_expr_quantifiers(v);
            }
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r);
            }
            for a in args {
                rewrite_expr_quantifiers(a);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            rewrite_expr_quantifiers(callee);
            for a in args {
                rewrite_expr_quantifiers(a);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            rewrite_expr_quantifiers(receiver);
            rewrite_expr_quantifiers(index);
            rewrite_expr_quantifiers(value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            rewrite_expr_quantifiers(receiver);
            if let Some(s) = start {
                rewrite_expr_quantifiers(s);
            }
            if let Some(e) = end {
                rewrite_expr_quantifiers(e);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr_quantifiers(cond);
            rewrite_expr_quantifiers(then_branch);
            rewrite_expr_quantifiers(else_branch);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                rewrite_var_decl(v);
            }
            for r in rhs {
                rewrite_expr_quantifiers(r);
            }
            rewrite_expr_quantifiers(body);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            rewrite_expr_quantifiers(scrutinee);
            for c in cases {
                rewrite_pattern(&mut c.pattern);
                rewrite_expr_quantifiers(&mut c.body);
            }
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            has_induction,
        } => {
            for b in binders.iter_mut() {
                rewrite_var_decl(b);
            }
            if let Some(r) = range {
                rewrite_expr_quantifiers(r);
            }
            rewrite_expr_quantifiers(body);
            for tg in triggers.iter_mut() {
                for t in tg {
                    rewrite_expr_quantifiers(t);
                }
            }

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
                        let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
                        let mut auto_t = Vec::new();
                        let mut cands = Vec::new();
                        collect_trigger_candidates(&conj, &bound, &mut cands);
                        auto_t.extend(select_trigger_groups(&bound, &cands));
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

            if triggers.is_empty() && !binders.is_empty() {
                let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
                let mut cands = Vec::new();
                collect_trigger_candidates(body, &bound, &mut cands);
                triggers.extend(select_trigger_groups(&bound, &cands));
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
                rewrite_var_decl(p);
            }
            for r in requires {
                rewrite_expr_quantifiers(r);
            }
            for r in reads {
                rewrite_expr_quantifiers(r);
            }
            rewrite_expr_quantifiers(body);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            rewrite_stmt(stmt);
            rewrite_expr_quantifiers(inner);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r);
            }
            for i in indices {
                rewrite_expr_quantifiers(i);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                rewrite_expr_quantifiers(d);
            }
            if let Some(i) = init {
                rewrite_expr_quantifiers(i);
            }
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _)
        | TypedExprKind::This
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
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            if let Some(r) = receiver {
                collect_trigger_candidates(r, bound, out);
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::DatatypeDestructor { receiver, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver, .. }
        | TypedExprKind::MapMember { receiver, .. }
        | TypedExprKind::Cardinality(receiver)
        | TypedExprKind::FieldRead { receiver, .. }
        | TypedExprKind::ArrayLength { receiver, .. }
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
        | TypedExprKind::Tuple(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() && matches!(expr.kind, TypedExprKind::DatatypeCtor { .. }) {
                out.push((expr.clone(), vars));
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            for (_, v) in updates {
                collect_trigger_candidates(v, bound, out);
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
        TypedExprKind::Match { scrutinee, cases } => {
            collect_trigger_candidates(scrutinee, bound, out);
            for c in cases {
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut case_out = Vec::new();
                collect_trigger_candidates(&c.body, bound, &mut case_out);
                for (cand, cvars) in case_out {
                    let mut used_pat = HashSet::new();
                    collect_free_locals(&cand, &pat_ids, &mut used_pat);
                    if used_pat.is_empty() {
                        out.push((cand, cvars));
                    }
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
        TypedExprKind::ChainedRel { first, ops } => {
            collect_trigger_candidates(first, bound, out);
            for (_, r) in ops {
                collect_trigger_candidates(r, bound, out);
            }
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. }
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::MultiSetFrom(inner)
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner) => {
            collect_trigger_candidates(inner, bound, out);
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
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_trigger_candidates(r, bound, out);
            }
            for i in indices {
                collect_trigger_candidates(i, bound, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_trigger_candidates(d, bound, out);
            }
            if let Some(i) = init {
                collect_trigger_candidates(i, bound, out);
            }
        }
        // Do not descend into inner quantifiers, lambdas, comprehensions, or stmt-exprs when
        // finding triggers for an outer quantifier.
        TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

pub(crate) fn collect_pattern_bound_locals(pat: &TypedPattern, out: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Var(v) => {
            out.insert(v.id);
        }
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_pattern_bound_locals(a, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pattern_bound_locals(left, out);
            collect_pattern_bound_locals(right, out);
        }
        TypedPattern::Wildcard(..) | TypedPattern::Lit(..) => {}
    }
}

fn collect_free_locals_pattern(
    pat: &TypedPattern,
    target: &HashSet<LocalId>,
    out: &mut HashSet<LocalId>,
) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => {
            if let Some(def) = &v.default {
                collect_free_locals(def, target, out);
            }
        }
        TypedPattern::Lit(e) => collect_free_locals(e, target, out),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_free_locals_pattern(a, target, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_free_locals_pattern(left, target, out);
            collect_free_locals_pattern(right, target, out);
        }
    }
}

fn collect_free_locals_assign_lhs(
    lhs: &TypedAssignLhs,
    target: &HashSet<LocalId>,
    out: &mut HashSet<LocalId>,
) {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => {
            if target.contains(id) {
                out.insert(*id);
            }
        }
        TypedAssignLhs::Field { receiver, .. } => collect_free_locals(receiver, target, out),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            collect_free_locals(receiver, target, out);
            for i in indices {
                collect_free_locals(i, target, out);
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn collect_free_locals_stmt(
    stmt: &TypedStmt,
    target: &mut HashSet<LocalId>,
    out: &mut HashSet<LocalId>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => {
            let mut inner = target.clone();
            for s in xs {
                collect_free_locals_stmt(s, &mut inner, out);
            }
        }
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                collect_free_locals(&e.expr, target, out);
            }
            let mut inner = target.clone();
            for s in body {
                collect_free_locals_stmt(s, &mut inner, out);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                if let Some(def) = &v.default {
                    collect_free_locals(def, target, out);
                }
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            collect_free_locals(e, target, out);
                        }
                    }
                    for v in vars {
                        target.remove(&v.id);
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => {
                    for v in vars {
                        target.remove(&v.id);
                    }
                    collect_free_locals(e, target, out);
                }
                None => {
                    for v in vars {
                        target.remove(&v.id);
                    }
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                collect_free_locals_assign_lhs(l, target, out);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_free_locals(e, target, out);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                collect_free_locals_assign_lhs(l, target, out);
            }
            collect_free_locals(predicate, target, out);
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            outs,
            ..
        } => {
            if let Some(r) = receiver {
                collect_free_locals(r, target, out);
            }
            for a in args {
                collect_free_locals(a, target, out);
            }
            for o in outs {
                collect_free_locals_assign_lhs(o, target, out);
            }
        }
        TypedStmtKind::ExprStmt(e) | TypedStmtKind::Assume { expr: e } => {
            collect_free_locals(e, target, out);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_free_locals(expr, target, out);
            if let Some(blk) = by_block {
                let mut inner = target.clone();
                for s in blk {
                    collect_free_locals_stmt(s, &mut inner, out);
                }
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_free_locals(c, target, out);
            }
            let mut inner_t = target.clone();
            for s in then_branch {
                collect_free_locals_stmt(s, &mut inner_t, out);
            }
            if let Some(el) = else_branch {
                let mut inner_e = target.clone();
                collect_free_locals_stmt(el, &mut inner_e, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_free_locals(g, target, out);
                let mut inner = target.clone();
                for s in b {
                    collect_free_locals_stmt(s, &mut inner, out);
                }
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
                collect_free_locals(c, target, out);
            }
            for i in invariants {
                collect_free_locals(&i.expr, target, out);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    collect_free_locals(e, target, out);
                }
            }
            for m in modifies {
                collect_free_locals(m, target, out);
            }
            if let Some(b) = body {
                let mut inner = target.clone();
                for s in b {
                    collect_free_locals_stmt(s, &mut inner, out);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            if let Some(def) = &var.default {
                collect_free_locals(def, target, out);
            }
            collect_free_locals(start, target, out);
            if let Some(e) = end {
                collect_free_locals(e, target, out);
            }
            let mut inner = target.clone();
            inner.remove(&var.id);
            for i in invariants {
                collect_free_locals(&i.expr, &inner, out);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    collect_free_locals(e, &inner, out);
                }
            }
            for m in modifies {
                collect_free_locals(m, &inner, out);
            }
            if let Some(b) = body {
                for s in b {
                    collect_free_locals_stmt(s, &mut inner, out);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_free_locals(scrutinee, target, out);
            for c in cases {
                collect_free_locals_pattern(&c.pattern, target, out);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut inner = target.clone();
                inner.retain(|id| !pat_ids.contains(id));
                for s in &c.body {
                    collect_free_locals_stmt(s, &mut inner, out);
                }
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            collect_free_locals(expr, target, out);
            if let Some(m) = msg {
                collect_free_locals(m, target, out);
            }
        }
        TypedStmtKind::Calc { lines, .. } => {
            for l in lines {
                collect_free_locals(&l.expr, target, out);
                for h in &l.hints {
                    let mut inner = target.clone();
                    for s in h {
                        collect_free_locals_stmt(s, &mut inner, out);
                    }
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders {
                if let Some(def) = &b.default {
                    collect_free_locals(def, target, out);
                }
            }
            let mut inner = target.clone();
            for b in binders {
                inner.remove(&b.id);
            }
            if let Some(r) = range {
                collect_free_locals(r, &inner, out);
            }
            for e in ensures {
                collect_free_locals(e, &inner, out);
            }
            if let Some(b) = body {
                for s in b {
                    collect_free_locals_stmt(s, &mut inner, out);
                }
            }
        }
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                collect_free_locals(v, target, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            let mut scoped = target.clone();
            collect_free_locals_stmt(inner, &mut scoped, out);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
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
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => collect_free_locals(e, target, out),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            collect_free_locals(left, target, out);
            collect_free_locals(right, target, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_free_locals(first, target, out);
            for (_, r) in ops {
                collect_free_locals(r, target, out);
            }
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
        TypedExprKind::FunctionCall { receiver, args, .. } => {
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
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. } => {
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_free_locals(receiver, target, out);
            for (_, v) in updates {
                collect_free_locals(v, target, out);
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
            for v in vars {
                if let Some(def) = &v.default {
                    collect_free_locals(def, target, out);
                }
            }
            for r in rhs {
                collect_free_locals(r, target, out);
            }
            let bound_ids: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
            let mut inner_target = target.clone();
            inner_target.retain(|id| !bound_ids.contains(id));
            collect_free_locals(body, &inner_target, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_free_locals(scrutinee, target, out);
            for c in cases {
                collect_free_locals_pattern(&c.pattern, target, out);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut inner_target = target.clone();
                inner_target.retain(|id| !pat_ids.contains(id));
                collect_free_locals(&c.body, &inner_target, out);
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders {
                if let Some(def) = &b.default {
                    collect_free_locals(def, target, out);
                }
            }
            let bound_ids: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
            let mut inner_target = target.clone();
            inner_target.retain(|id| !bound_ids.contains(id));
            if let Some(r) = range {
                collect_free_locals(r, &inner_target, out);
            }
            collect_free_locals(body, &inner_target, out);
            for tg in triggers {
                for t in tg {
                    collect_free_locals(t, &inner_target, out);
                }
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
                if let Some(def) = &b.default {
                    collect_free_locals(def, target, out);
                }
            }
            let bound_ids: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
            let mut inner_target = target.clone();
            inner_target.retain(|id| !bound_ids.contains(id));
            if let Some(r) = range {
                collect_free_locals(r, &inner_target, out);
            }
            if let Some(t) = term {
                collect_free_locals(t, &inner_target, out);
            }
            if let Some(v) = map_val {
                collect_free_locals(v, &inner_target, out);
            }
            for tg in triggers {
                for t in tg {
                    collect_free_locals(t, &inner_target, out);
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
                if let Some(def) = &p.default {
                    collect_free_locals(def, target, out);
                }
            }
            let bound_ids: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            let mut inner_target = target.clone();
            inner_target.retain(|id| !bound_ids.contains(id));
            for r in requires {
                collect_free_locals(r, &inner_target, out);
            }
            for r in reads {
                collect_free_locals(r, &inner_target, out);
            }
            collect_free_locals(body, &inner_target, out);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let mut inner_target = target.clone();
            collect_free_locals_stmt(stmt, &mut inner_target, out);
            collect_free_locals(inner, &inner_target, out);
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
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_free_locals(r, target, out);
            }
            for i in indices {
                collect_free_locals(i, target, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_free_locals(d, target, out);
            }
            if let Some(i) = init {
                collect_free_locals(i, target, out);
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
    }
}

fn expr_strictly_contains(outer: &TypedExpr, inner: &TypedExpr) -> bool {
    let inner_key = canonical_expr_key(inner);
    contains_expr_key(outer, &inner_key, true)
}

#[allow(clippy::too_many_lines)]
fn contains_expr_key(expr: &TypedExpr, needle_key: &str, is_root: bool) -> bool {
    if !is_root && canonical_expr_key(expr) == needle_key {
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
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => contains_expr_key(e, needle_key, false),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            contains_expr_key(left, needle_key, false)
                || contains_expr_key(right, needle_key, false)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            contains_expr_key(first, needle_key, false)
                || ops
                    .iter()
                    .any(|(_, r)| contains_expr_key(r, needle_key, false))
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
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            receiver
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
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. } => {
            args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().any(|(k, v)| {
            contains_expr_key(k, needle_key, false) || contains_expr_key(v, needle_key, false)
        }),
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
        TypedExprKind::Match { scrutinee, cases } => {
            contains_expr_key(scrutinee, needle_key, false)
                || cases
                    .iter()
                    .any(|c| contains_expr_key(&c.body, needle_key, false))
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
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            receiver
                .as_ref()
                .is_some_and(|r| contains_expr_key(r, needle_key, false))
                || indices
                    .iter()
                    .any(|i| contains_expr_key(i, needle_key, false))
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter().any(|d| contains_expr_key(d, needle_key, false))
                || init
                    .as_ref()
                    .is_some_and(|i| contains_expr_key(i, needle_key, false))
        }
        TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => false,
    }
}

#[allow(clippy::too_many_lines)]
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
            op: UnOp::Neg,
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
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => uses_arith_on_bound(e, bound),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => uses_arith_on_bound(left, bound) || uses_arith_on_bound(right, bound),
        TypedExprKind::ChainedRel { first, ops } => {
            uses_arith_on_bound(first, bound)
                || ops.iter().any(|(_, r)| uses_arith_on_bound(r, bound))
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
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            receiver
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
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. } => {
            args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| uses_arith_on_bound(k, bound) || uses_arith_on_bound(v, bound)),
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            uses_arith_on_bound(receiver, bound)
                || updates.iter().any(|(_, v)| uses_arith_on_bound(v, bound))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            uses_arith_on_bound(cond, bound)
                || uses_arith_on_bound(then_branch, bound)
                || uses_arith_on_bound(else_branch, bound)
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            if rhs.iter().any(|r| uses_arith_on_bound(r, bound)) {
                return true;
            }
            let let_ids: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
            let mut inner_bound = bound.clone();
            inner_bound.retain(|id| !let_ids.contains(id));
            uses_arith_on_bound(body, &inner_bound)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            if uses_arith_on_bound(scrutinee, bound) {
                return true;
            }
            cases.iter().any(|c| {
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut inner_bound = bound.clone();
                inner_bound.retain(|id| !pat_ids.contains(id));
                uses_arith_on_bound(&c.body, &inner_bound)
            })
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            receiver
                .as_ref()
                .is_some_and(|r| uses_arith_on_bound(r, bound))
                || indices.iter().any(|i| uses_arith_on_bound(i, bound))
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter().any(|d| uses_arith_on_bound(d, bound))
                || init.as_ref().is_some_and(|i| uses_arith_on_bound(i, bound))
        }
        TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => false,
    }
}

pub(crate) fn canonical_expr_key(expr: &TypedExpr) -> String {
    let mut out = String::new();
    write_canonical_expr_key(&mut out, expr);
    out
}

pub(crate) fn write_canonical_expr_key(out: &mut String, expr: &TypedExpr) {
    let mut binders = Vec::new();
    write_expr_key(out, expr, &mut binders);
}

#[allow(clippy::too_many_lines)]
fn write_ty_key(out: &mut String, ty: &Ty) {
    match ty {
        Ty::Bool => out.push('B'),
        Ty::Int => out.push('I'),
        Ty::Nat => out.push('N'),
        Ty::Real => out.push('R'),
        Ty::Char => out.push('C'),
        Ty::Seq(t) => {
            out.push_str("Seq<");
            write_ty_key(out, t);
            out.push('>');
        }
        Ty::Set(t) => {
            out.push_str("Set<");
            write_ty_key(out, t);
            out.push('>');
        }
        Ty::ISet(t) => {
            out.push_str("ISet<");
            write_ty_key(out, t);
            out.push('>');
        }
        Ty::MultiSet(t) => {
            out.push_str("MSet<");
            write_ty_key(out, t);
            out.push('>');
        }
        Ty::Map(k, v) => {
            out.push_str("Map<");
            write_ty_key(out, k);
            out.push(',');
            write_ty_key(out, v);
            out.push('>');
        }
        Ty::IMap(k, v) => {
            out.push_str("IMap<");
            write_ty_key(out, k);
            out.push(',');
            write_ty_key(out, v);
            out.push('>');
        }
        Ty::Tuple(ts) => {
            out.push('(');
            for (i, t) in ts.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, t);
            }
            out.push(')');
        }
        Ty::Ghost(t) => {
            out.push_str("Ghost<");
            write_ty_key(out, t);
            out.push('>');
        }
        Ty::Arrow { kind, params, ret } => {
            let _ = write!(out, "Fn({kind:?},");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, p);
            }
            out.push_str("->");
            write_ty_key(out, ret);
            out.push(')');
        }
        Ty::Datatype { id, args, .. } => {
            write_def_ty_args(out, "Dt", id.0, args);
        }
        Ty::Subset { id, base, args, .. } => {
            let _ = write!(out, "Sub({}:", id.0);
            write_ty_key(out, base);
            for a in args {
                out.push(',');
                write_ty_key(out, a);
            }
            out.push(')');
        }
        Ty::Newtype { id, base, .. } => {
            let _ = write!(out, "Nt({}:", id.0);
            write_ty_key(out, base);
            out.push(')');
        }
        Ty::Opaque { id, args, .. } => {
            write_def_ty_args(out, "Opq", id.0, args);
        }
        Ty::Class {
            id, args, nullable, ..
        } => {
            let _ = write!(out, "Cls({}:{nullable}", id.0);
            for a in args {
                out.push(',');
                write_ty_key(out, a);
            }
            out.push(')');
        }
        Ty::Trait {
            id, args, nullable, ..
        } => {
            let _ = write!(out, "Tr({}:{nullable}", id.0);
            for a in args {
                out.push(',');
                write_ty_key(out, a);
            }
            out.push(')');
        }
        Ty::Array {
            dims,
            elem,
            nullable,
        } => {
            let _ = write!(out, "Arr({dims}:{nullable}:");
            write_ty_key(out, elem);
            out.push(')');
        }
        Ty::BitVec(w) => {
            let _ = write!(out, "Bv{w}");
        }
        Ty::Ordinal => out.push_str("Ord"),
        Ty::Field => out.push_str("Fld"),
        Ty::Object { nullable } => {
            let _ = write!(out, "Obj({nullable})");
        }
        Ty::TypeParam { id, .. } => {
            let _ = write!(out, "Tp({id})");
        }
        Ty::Proxy(id) => {
            let _ = write!(out, "Px({id})");
        }
        Ty::Error => out.push_str("Err"),
    }
}

fn write_def_ty_args(out: &mut String, tag: &str, id: u32, args: &[Ty]) {
    let _ = write!(out, "{tag}({id}");
    for a in args {
        out.push(',');
        write_ty_key(out, a);
    }
    out.push(')');
}

fn write_var_decl_key(out: &mut String, v: &VarDeclHir, binders: &mut Vec<LocalId>) {
    write_ty_key(out, &v.ty);
    if v.is_ghost {
        out.push('g');
    }
    if v.is_assumption {
        out.push('a');
    }
    if let Some(def) = &v.default {
        out.push('=');
        write_expr_key(out, def, binders);
    }
}

fn write_spec_clause_key(out: &mut String, spec: &SpecClauseHir, binders: &mut Vec<LocalId>) {
    let k = match spec.kind {
        SpecKind::Requires => "req",
        SpecKind::Ensures => "ens",
        SpecKind::Invariant => "inv",
    };
    let _ = write!(out, "{k}({},", spec.is_free);
    if let Some(lbl) = &spec.label {
        let _ = write!(out, "{lbl}:");
    }
    write_expr_key(out, &spec.expr, binders);
    out.push(')');
}

fn write_pattern_key(out: &mut String, pat: &TypedPattern, binders: &mut Vec<LocalId>) {
    match pat {
        TypedPattern::Wildcard(ty, _) => {
            out.push_str("_:");
            write_ty_key(out, ty);
        }
        TypedPattern::Var(v) => {
            out.push_str("PV(");
            write_var_decl_key(out, v, binders);
            out.push(')');
            binders.push(v.id);
        }
        TypedPattern::Lit(e) => {
            out.push_str("PL(");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            type_args,
            args,
            ..
        } => {
            let _ = write!(out, "PC({},{ctor_idx}[", datatype.0);
            for (i, t) in type_args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, t);
            }
            out.push_str("](");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_pattern_key(out, a, binders);
            }
            out.push_str("))");
        }
        TypedPattern::Tuple { elems, .. } => {
            out.push_str("PT(");
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_pattern_key(out, e, binders);
            }
            out.push(')');
        }
        TypedPattern::Or { left, right, .. } => {
            out.push_str("PO(");
            let saved = binders.len();
            write_pattern_key(out, left, binders);
            binders.truncate(saved);
            out.push('|');
            write_pattern_key(out, right, binders);
            out.push(')');
        }
    }
}

fn write_assign_lhs_key(out: &mut String, lhs: &TypedAssignLhs, binders: &mut Vec<LocalId>) {
    match lhs {
        TypedAssignLhs::Local(id, _, ty, _) => {
            write_local_ref_key(out, *id, binders);
            out.push(':');
            write_ty_key(out, ty);
        }
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ..
        } => {
            out.push_str("LF(");
            write_expr_key(out, receiver, binders);
            let _ = write!(out, ",{:?},{field})", owner.map(|d| d.0));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            out.push_str("LI(");
            write_expr_key(out, receiver, binders);
            for i in indices {
                out.push(',');
                write_expr_key(out, i, binders);
            }
            out.push(')');
        }
    }
}

fn write_assign_rhs_key(out: &mut String, rhs: &TypedAssignRhs, binders: &mut Vec<LocalId>) {
    match rhs {
        TypedAssignRhs::Expr(e) => write_expr_key(out, e, binders),
        TypedAssignRhs::Havoc(_) => out.push('*'),
    }
}

fn write_decreases_key(out: &mut String, dec: &TypedDecreases, binders: &mut Vec<LocalId>) {
    match dec {
        TypedDecreases::Star(_) => out.push('*'),
        TypedDecreases::Expr(e) => write_expr_key(out, e, binders),
    }
}

#[allow(clippy::too_many_lines)]
fn write_stmt_key(out: &mut String, stmt: &TypedStmt, binders: &mut Vec<LocalId>) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => {
            out.push('{');
            let saved = binders.len();
            for s in xs {
                write_stmt_key(out, s, binders);
                out.push(';');
            }
            binders.truncate(saved);
            out.push('}');
        }
        TypedStmtKind::VarDecl { vars, init } => {
            out.push_str("var(");
            for (i, v) in vars.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_var_decl_key(out, v, binders);
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    out.push_str(":=");
                    for (i, r) in rs.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        write_assign_rhs_key(out, r, binders);
                    }
                    for v in vars {
                        binders.push(v.id);
                    }
                }
                Some(TypedVarInit::SuchThat {
                    predicate: e,
                    has_assume,
                }) => {
                    for v in vars {
                        binders.push(v.id);
                    }
                    let _ = write!(out, ":|({has_assume},");
                    write_expr_key(out, e, binders);
                    out.push(')');
                }
                None => {
                    for v in vars {
                        binders.push(v.id);
                    }
                }
            }
            out.push(')');
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            out.push_str("asg(");
            for (i, l) in lhs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_assign_lhs_key(out, l, binders);
            }
            out.push_str(":=");
            for (i, r) in rhs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_assign_rhs_key(out, r, binders);
            }
            out.push(')');
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            out.push_str("asgST(");
            for (i, l) in lhs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_assign_lhs_key(out, l, binders);
            }
            out.push_str(":|");
            write_expr_key(out, predicate, binders);
            out.push(')');
        }
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            args,
            outs,
        } => {
            let _ = write!(out, "mcall({}[", method.0);
            for (i, t) in type_args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, t);
            }
            out.push_str("](");
            if let Some(r) = receiver {
                write_expr_key(out, r, binders);
                out.push('.');
            }
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, a, binders);
            }
            out.push_str(")->");
            for (i, o) in outs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_assign_lhs_key(out, o, binders);
            }
            out.push(')');
        }
        TypedStmtKind::ExprStmt(e) => {
            out.push_str("expr(");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push_str("if(");
            if let Some(c) = cond {
                write_expr_key(out, c, binders);
            } else {
                out.push('*');
            }
            out.push_str("){");
            let saved = binders.len();
            for s in then_branch {
                write_stmt_key(out, s, binders);
                out.push(';');
            }
            binders.truncate(saved);
            out.push('}');
            if let Some(el) = else_branch {
                out.push_str("else");
                write_stmt_key(out, el, binders);
                binders.truncate(saved);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            out.push_str("ifcase(");
            for (g, b, _) in cases {
                out.push_str("case ");
                write_expr_key(out, g, binders);
                out.push('{');
                let saved = binders.len();
                for s in b {
                    write_stmt_key(out, s, binders);
                    out.push(';');
                }
                binders.truncate(saved);
                out.push('}');
            }
            out.push(')');
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            out.push_str("while(");
            if let Some(c) = cond {
                write_expr_key(out, c, binders);
            } else {
                out.push('*');
            }
            out.push(')');
            for i in invariants {
                write_spec_clause_key(out, i, binders);
            }
            for d in decreases {
                write_decreases_key(out, d, binders);
            }
            for m in modifies {
                write_expr_key(out, m, binders);
            }
            if let Some(b) = body {
                out.push('{');
                let saved = binders.len();
                for s in b {
                    write_stmt_key(out, s, binders);
                    out.push(';');
                }
                binders.truncate(saved);
                out.push('}');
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
            out.push_str("for(");
            write_var_decl_key(out, var, binders);
            out.push_str(":=");
            write_expr_key(out, start, binders);
            let _ = write!(out, " {dir:?} ");
            if let Some(e) = end {
                write_expr_key(out, e, binders);
            } else {
                out.push('*');
            }
            let saved = binders.len();
            binders.push(var.id);
            for i in invariants {
                write_spec_clause_key(out, i, binders);
            }
            for d in decreases {
                write_decreases_key(out, d, binders);
            }
            for m in modifies {
                write_expr_key(out, m, binders);
            }
            if let Some(b) = body {
                out.push('{');
                for s in b {
                    write_stmt_key(out, s, binders);
                    out.push(';');
                }
                out.push('}');
            }
            binders.truncate(saved);
            out.push(')');
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            out.push_str("smatch(");
            write_expr_key(out, scrutinee, binders);
            for c in cases {
                out.push_str("case ");
                let saved = binders.len();
                write_pattern_key(out, &c.pattern, binders);
                out.push_str("=>");
                for s in &c.body {
                    write_stmt_key(out, s, binders);
                    out.push(';');
                }
                binders.truncate(saved);
            }
            out.push(')');
        }
        TypedStmtKind::Assert {
            label,
            expr,
            by_block,
            is_split_here,
            is_focus,
        } => {
            let _ = write!(out, "assert({label:?},{is_split_here},{is_focus},");
            write_expr_key(out, expr, binders);
            if let Some(blk) = by_block {
                out.push_str("by{");
                let saved = binders.len();
                for s in blk {
                    write_stmt_key(out, s, binders);
                    out.push(';');
                }
                binders.truncate(saved);
                out.push('}');
            }
            out.push(')');
        }
        TypedStmtKind::Assume { expr } => {
            out.push_str("assume(");
            write_expr_key(out, expr, binders);
            out.push(')');
        }
        TypedStmtKind::Expect { expr, msg } => {
            out.push_str("expect(");
            write_expr_key(out, expr, binders);
            if let Some(m) = msg {
                out.push(',');
                write_expr_key(out, m, binders);
            }
            out.push(')');
        }
        TypedStmtKind::Reveal { targets, labels } => {
            out.push_str("reveal(");
            for t in targets {
                let _ = write!(out, "{},", t.0);
            }
            for l in labels {
                let _ = write!(out, "{l},");
            }
            out.push(')');
        }
        TypedStmtKind::Calc { default_op, lines } => {
            let _ = write!(out, "calc({default_op:?},");
            for l in lines {
                let _ = write!(out, "{:?}:", l.op);
                write_expr_key(out, &l.expr, binders);
                for h in &l.hints {
                    out.push('{');
                    let saved = binders.len();
                    for s in h {
                        write_stmt_key(out, s, binders);
                        out.push(';');
                    }
                    binders.truncate(saved);
                    out.push('}');
                }
            }
            out.push(')');
        }
        TypedStmtKind::Forall {
            binders: f_binders,
            range,
            ensures,
            body,
        } => {
            out.push_str("sforall(");
            let saved = binders.len();
            for b in f_binders {
                write_var_decl_key(out, b, binders);
            }
            for b in f_binders {
                binders.push(b.id);
            }
            if let Some(r) = range {
                out.push('|');
                write_expr_key(out, r, binders);
            }
            for e in ensures {
                out.push_str("ens ");
                write_expr_key(out, e, binders);
            }
            if let Some(b) = body {
                out.push('{');
                for s in b {
                    write_stmt_key(out, s, binders);
                    out.push(';');
                }
                out.push('}');
            }
            binders.truncate(saved);
            out.push(')');
        }
        TypedStmtKind::Return { values } => {
            out.push_str("ret(");
            for (i, v) in values.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, v, binders);
            }
            out.push(')');
        }
        TypedStmtKind::Break { label, count } => {
            let _ = write!(out, "break({label:?},{count})");
        }
        TypedStmtKind::Continue { label } => {
            let _ = write!(out, "cont({label:?})");
        }
        TypedStmtKind::Label { label, stmt: inner } => {
            let _ = write!(out, "lbl({label}:");
            let saved = binders.len();
            write_stmt_key(out, inner, binders);
            binders.truncate(saved);
            out.push(')');
        }
        TypedStmtKind::Print(args) => {
            out.push_str("print(");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, a, binders);
            }
            out.push(')');
        }
        TypedStmtKind::Opaque { ensures, body } => {
            out.push_str("opaque(");
            for e in ensures {
                write_spec_clause_key(out, e, binders);
            }
            out.push('{');
            let saved = binders.len();
            for s in body {
                write_stmt_key(out, s, binders);
                out.push(';');
            }
            binders.truncate(saved);
            out.push_str("})");
        }
    }
}

fn write_local_ref_key(out: &mut String, id: LocalId, binders: &[LocalId]) {
    if let Some(pos) = binders.iter().rposition(|b| *b == id) {
        let db = binders.len().saturating_sub(1).saturating_sub(pos);
        let _ = write!(out, "B{db}");
    } else {
        let _ = write!(out, "L{}", id.0);
    }
}

#[allow(clippy::too_many_lines)]
fn write_expr_key(out: &mut String, expr: &TypedExpr, binders: &mut Vec<LocalId>) {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => {
            let _ = write!(out, "b:{b}");
        }
        TypedExprKind::IntLit(s) => {
            let _ = write!(out, "i:{s}:");
            write_ty_key(out, &expr.ty);
        }
        TypedExprKind::RealLit(s) => {
            let _ = write!(out, "r:{s}");
        }
        TypedExprKind::CharLit(s, raw) => {
            let _ = write!(out, "c:{s:?}:{raw:?}");
        }
        TypedExprKind::StringLit(s, raw) => {
            let _ = write!(out, "s:{s:?}:{raw:?}");
        }
        TypedExprKind::Local(id, _) => write_local_ref_key(out, *id, binders),
        TypedExprKind::ConstRef(id, _) => {
            let _ = write!(out, "K{}", id.0);
        }
        TypedExprKind::This => out.push_str("this"),
        TypedExprKind::Null => out.push_str("null"),
        TypedExprKind::Tuple(xs) => write_expr_list_key(out, "tup", xs, binders),
        TypedExprKind::TupleIndex { receiver, index } => {
            out.push_str("tidx(");
            write_expr_key(out, receiver, binders);
            let _ = write!(out, ",{index})");
        }
        TypedExprKind::SeqDisplay(xs) => write_expr_list_key(out, "seq", xs, binders),
        TypedExprKind::SeqComprehension { len, init } => {
            out.push_str("seqc(");
            write_expr_key(out, len, binders);
            out.push(',');
            write_expr_key(out, init, binders);
            out.push(')');
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            let tag = if *is_iset { "iset" } else { "set" };
            write_expr_list_key(out, tag, elems, binders);
        }
        TypedExprKind::MultiSetDisplay(xs) => write_expr_list_key(out, "mset", xs, binders),
        TypedExprKind::MultiSetFrom(e) => {
            out.push_str("mset_from(");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            out.push_str(if *is_imap { "imap(" } else { "map(" });
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, k, binders);
                out.push_str("=>");
                write_expr_key(out, v, binders);
            }
            out.push(')');
        }
        TypedExprKind::SetComprehension {
            kind,
            binders: q_binders,
            range,
            term,
            map_val,
            triggers,
        } => {
            let _ = write!(out, "comp({kind:?},[");
            let saved = binders.len();
            for (i, b) in q_binders.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_var_decl_key(out, b, binders);
            }
            for b in q_binders {
                binders.push(b.id);
            }
            out.push(']');
            if let Some(r) = range {
                out.push('|');
                write_expr_key(out, r, binders);
            }
            if let Some(t) = term {
                out.push_str("::");
                write_expr_key(out, t, binders);
            }
            if let Some(v) = map_val {
                out.push_str(":=");
                write_expr_key(out, v, binders);
            }
            for tg in triggers {
                out.push('{');
                for (i, t) in tg.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_expr_key(out, t, binders);
                }
                out.push('}');
            }
            binders.truncate(saved);
            out.push(')');
        }
        TypedExprKind::Cardinality(e) => {
            out.push('|');
            write_expr_key(out, e, binders);
            out.push('|');
        }
        TypedExprKind::Unary { op, expr: e } => {
            let _ = write!(out, "u({op:?},");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedExprKind::Binary { op, left, right } => {
            let _ = write!(out, "bin({op:?},");
            write_expr_key(out, left, binders);
            out.push(',');
            write_expr_key(out, right, binders);
            out.push(')');
        }
        TypedExprKind::ChainedRel { first, ops } => {
            out.push_str("chain(");
            write_expr_key(out, first, binders);
            for (op, r) in ops {
                let _ = write!(out, ",{op:?}:");
                write_expr_key(out, r, binders);
            }
            out.push(')');
        }
        TypedExprKind::Cast { expr: e, to } => {
            out.push_str("as(");
            write_expr_key(out, e, binders);
            out.push(':');
            write_ty_key(out, to);
            out.push(')');
        }
        TypedExprKind::IsType { expr: e, target } => {
            out.push_str("is(");
            write_expr_key(out, e, binders);
            out.push(':');
            write_ty_key(out, target);
            out.push(')');
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args,
            args,
        } => {
            let _ = write!(out, "ctor({},{ctor_idx}[", datatype.0);
            for (i, t) in type_args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, t);
            }
            out.push_str("](");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, a, binders);
            }
            out.push_str("))");
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let _ = write!(out, "disc({},{ctor_idx},", datatype.0);
            write_expr_key(out, receiver, binders);
            out.push(')');
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let _ = write!(out, "dtor({},{field_name},", datatype.0);
            write_expr_key(out, receiver, binders);
            out.push(')');
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let _ = write!(out, "dtupd({},", datatype.0);
            write_expr_key(out, receiver, binders);
            for (name, val) in updates {
                let _ = write!(out, ",{name}:=");
                write_expr_key(out, val, binders);
            }
            out.push(')');
        }
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
        } => {
            let _ = write!(out, "call({}[", func.0);
            for (i, t) in type_args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, t);
            }
            out.push_str("](");
            if let Some(r) = receiver {
                write_expr_key(out, r, binders);
                out.push('.');
            }
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, a, binders);
            }
            out.push_str("))");
        }
        TypedExprKind::Apply { callee, args } => {
            write_callee_args_key(out, "app", callee, args, binders);
        }
        TypedExprKind::ArrowRequires { callee, args } => {
            write_callee_args_key(out, "areq", callee, args, binders);
        }
        TypedExprKind::ArrowReads { callee, args } => {
            write_callee_args_key(out, "aread", callee, args, binders);
        }
        TypedExprKind::Index { receiver, indices } => {
            write_callee_args_key(out, "idx", receiver, indices, binders);
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            out.push_str("iupd(");
            write_expr_key(out, receiver, binders);
            out.push(',');
            write_expr_key(out, index, binders);
            out.push(',');
            write_expr_key(out, value, binders);
            out.push(')');
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            out.push_str("slice(");
            write_expr_key(out, receiver, binders);
            out.push(',');
            if let Some(s) = start {
                write_expr_key(out, s, binders);
            }
            out.push_str("..");
            if let Some(e) = end {
                write_expr_key(out, e, binders);
            }
            out.push(')');
        }
        TypedExprKind::MapMember { receiver, member } => {
            let _ = write!(out, "mmem({member:?},");
            write_expr_key(out, receiver, binders);
            out.push(')');
        }
        TypedExprKind::RealFloor(e) => {
            out.push_str("floor(");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push_str("ite(");
            write_expr_key(out, cond, binders);
            out.push(',');
            write_expr_key(out, then_branch, binders);
            out.push(',');
            write_expr_key(out, else_branch, binders);
            out.push(')');
        }
        TypedExprKind::Let {
            is_ghost,
            vars,
            is_such_that,
            rhs,
            body,
        } => {
            let _ = write!(out, "let({is_ghost},{is_such_that},[");
            let saved = binders.len();
            for (i, v) in vars.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_var_decl_key(out, v, binders);
            }
            out.push_str("]=");
            if *is_such_that {
                for v in vars {
                    binders.push(v.id);
                }
            }
            for (i, r) in rhs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, r, binders);
            }
            if !*is_such_that {
                for v in vars {
                    binders.push(v.id);
                }
            }
            out.push(';');
            write_expr_key(out, body, binders);
            binders.truncate(saved);
            out.push(')');
        }
        TypedExprKind::Match { scrutinee, cases } => {
            out.push_str("match(");
            write_expr_key(out, scrutinee, binders);
            for c in cases {
                out.push('|');
                let saved = binders.len();
                write_pattern_key(out, &c.pattern, binders);
                out.push_str("=>");
                write_expr_key(out, &c.body, binders);
                binders.truncate(saved);
            }
            out.push(')');
        }
        TypedExprKind::Quantifier {
            kind,
            binders: q_binders,
            range,
            body,
            triggers,
            has_induction,
        } => {
            let _ = write!(out, "q({kind:?},{has_induction},[");
            let saved = binders.len();
            for (i, b) in q_binders.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_var_decl_key(out, b, binders);
            }
            for b in q_binders {
                binders.push(b.id);
            }
            out.push(']');
            if let Some(r) = range {
                out.push('|');
                write_expr_key(out, r, binders);
            }
            out.push_str("::");
            write_expr_key(out, body, binders);
            for tg in triggers {
                out.push('{');
                for (i, t) in tg.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_expr_key(out, t, binders);
                }
                out.push('}');
            }
            binders.truncate(saved);
            out.push(')');
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            reads_star,
            body,
        } => {
            let _ = write!(out, "lam({reads_star},[");
            let saved = binders.len();
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_var_decl_key(out, p, binders);
            }
            for p in params {
                binders.push(p.id);
            }
            out.push(']');
            for r in requires {
                out.push_str("req ");
                write_expr_key(out, r, binders);
            }
            for r in reads {
                out.push_str("read ");
                write_expr_key(out, r, binders);
            }
            out.push_str("=>");
            write_expr_key(out, body, binders);
            binders.truncate(saved);
            out.push(')');
        }
        TypedExprKind::Old { at_label, expr: e } => {
            let _ = write!(out, "old({at_label:?},");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedExprKind::Fresh { at_label, expr: e } => {
            let _ = write!(out, "fresh({at_label:?},");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedExprKind::Allocated(e) => {
            out.push_str("allocated(");
            write_expr_key(out, e, binders);
            out.push(')');
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            out.push_str("sexpr(");
            let saved = binders.len();
            write_stmt_key(out, stmt, binders);
            out.push(';');
            write_expr_key(out, inner, binders);
            binders.truncate(saved);
            out.push(')');
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            out.push_str("fld(");
            write_expr_key(out, receiver, binders);
            let _ = write!(out, ",{:?},{field})", owner.map(|d| d.0));
        }
        TypedExprKind::MemLoc {
            receiver,
            field,
            indices,
        } => {
            out.push_str("mloc(");
            if let Some(r) = receiver {
                write_expr_key(out, r, binders);
            }
            let _ = write!(out, ",{field:?}[");
            for (i, idx) in indices.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, idx, binders);
            }
            out.push_str("])");
        }
        TypedExprKind::ArrayLength { receiver, dim } => {
            out.push_str("alen(");
            write_expr_key(out, receiver, binders);
            let _ = write!(out, ",{dim})");
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
        } => {
            let _ = write!(
                out,
                "newobj({:?},{:?}[",
                class_id.map(|d| d.0),
                ctor_id.map(|d| d.0)
            );
            for (i, t) in type_args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ty_key(out, t);
            }
            out.push_str("](");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, a, binders);
            }
            out.push_str("))");
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
        } => {
            out.push_str("newarr(");
            write_ty_key(out, elem_ty);
            out.push('[');
            for (i, d) in dims.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, d, binders);
            }
            out.push(']');
            if let Some(i) = init {
                out.push('=');
                write_expr_key(out, i, binders);
            }
            out.push(')');
        }
        TypedExprKind::Unchanged { at_label, exprs } => {
            let _ = write!(out, "unch({at_label:?},");
            for (i, e) in exprs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expr_key(out, e, binders);
            }
            out.push(')');
        }
        TypedExprKind::Unreachable => out.push_str("unreach"),
        TypedExprKind::Error => out.push_str("err"),
    }
}

fn write_expr_list_key(
    out: &mut String,
    tag: &str,
    exprs: &[TypedExpr],
    binders: &mut Vec<LocalId>,
) {
    out.push_str(tag);
    out.push('(');
    for (i, e) in exprs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_expr_key(out, e, binders);
    }
    out.push(')');
}

fn write_callee_args_key(
    out: &mut String,
    tag: &str,
    callee: &TypedExpr,
    args: &[TypedExpr],
    binders: &mut Vec<LocalId>,
) {
    out.push_str(tag);
    out.push('(');
    write_expr_key(out, callee, binders);
    out.push('[');
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_expr_key(out, a, binders);
    }
    out.push_str("])");
}

#[allow(clippy::too_many_lines)]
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
            if seen.insert(canonical_expr_key(term)) {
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
