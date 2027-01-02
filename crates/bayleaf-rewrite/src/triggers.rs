use std::fmt::Write as _;

use bayleaf_core::{FastHashMap as HashMap, FastHashSet as HashSet, Span};
use bayleaf_resolve::{
    DefId, LocalId, ResolvedProgram, SpecClauseHir, SpecKind, Ty, TypedAssignLhs, TypedAssignRhs,
    TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir,
};
use bayleaf_syntax::{BinOp, QuantKind, UnOp};

#[derive(Clone, Copy)]
struct QuantTriggerFlags {
    allow_matching_loop: bool,
    no_matching_loop_rewrite: bool,
    no_auto_triggers: bool,
}

struct TriggerCtx<'a> {
    manual_triggers: bool,
    recursive_postcondition: Option<DefId>,
    next_local_id: &'a mut u32,
    nat_synonym_checks: &'a std::collections::HashSet<Span>,
    unlifted_bodies: HashMap<LocalId, crate::OriginalQuantifier>,
}

#[allow(clippy::too_many_lines)]
pub(crate) fn rewrite_quantifiers_and_triggers_with_id(
    prog: &mut ResolvedProgram,
    manual_triggers: bool,
    verify_included: bool,
    next_local_id: &mut u32,
) -> HashMap<LocalId, crate::OriginalQuantifier> {
    let mut ctx = TriggerCtx {
        manual_triggers,
        recursive_postcondition: None,
        next_local_id,
        nat_synonym_checks: &prog.nat_synonym_checks,
        unlifted_bodies: HashMap::default(),
    };
    for dt in &mut prog.datatypes {
        for ctor in &mut dt.ctors {
            for field in &mut ctor.params {
                if let Some(def) = &mut field.default {
                    rewrite_expr_quantifiers(def, &mut ctx);
                }
            }
        }
    }
    for sub in &mut prog.subsets {
        rewrite_var_decl(&mut sub.binder, &mut ctx);
        rewrite_expr_quantifiers(&mut sub.constraint, &mut ctx);
        if let Some(w) = sub.witness.expr_mut() {
            rewrite_expr_quantifiers(w, &mut ctx);
        }
    }
    for nt in &mut prog.newtypes {
        if let Some(binder) = &mut nt.binder {
            rewrite_var_decl(binder, &mut ctx);
        }
        if let Some(constraint) = &mut nt.constraint {
            rewrite_expr_quantifiers(constraint, &mut ctx);
        }
        if let Some(w) = nt.witness.expr_mut() {
            rewrite_expr_quantifiers(w, &mut ctx);
        }
    }
    for c in &mut prog.consts {
        if let Some(init) = &mut c.init {
            rewrite_expr_quantifiers(init, &mut ctx);
        }
    }
    for f in &mut prog.functions {
        if let Some(this_p) = &mut f.this_param {
            rewrite_var_decl(this_p, &mut ctx);
        }
        for p in &mut f.params {
            rewrite_var_decl(p, &mut ctx);
        }
        if let Some(ret) = &mut f.return_var {
            rewrite_var_decl(ret, &mut ctx);
        }
        for req in &mut f.requires {
            rewrite_expr_quantifiers(&mut req.expr, &mut ctx);
        }
        ctx.recursive_postcondition = f.is_recursive.then_some(f.id);
        for ens in &mut f.ensures {
            rewrite_expr_quantifiers(&mut ens.expr, &mut ctx);
        }
        ctx.recursive_postcondition = None;
        for r in &mut f.reads {
            rewrite_expr_quantifiers(r, &mut ctx);
        }
        for d in &mut f.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e, &mut ctx);
            }
        }
        if let Some(body) = &mut f.body {
            rewrite_expr_quantifiers(body, &mut ctx);
        }
        if (!f.is_included || verify_included)
            && let Some(stmts) = &mut f.by_method
        {
            rewrite_stmt_list(stmts, &mut ctx);
        }
    }
    for m in &mut prog.methods {
        if let Some(this_p) = &mut m.this_param {
            rewrite_var_decl(this_p, &mut ctx);
        }
        for p in &mut m.params {
            rewrite_var_decl(p, &mut ctx);
        }
        for r in &mut m.returns {
            rewrite_var_decl(r, &mut ctx);
        }
        for req in &mut m.requires {
            rewrite_expr_quantifiers(&mut req.expr, &mut ctx);
        }
        for ens in &mut m.ensures {
            rewrite_expr_quantifiers(&mut ens.expr, &mut ctx);
        }
        for r in &mut m.reads {
            rewrite_expr_quantifiers(r, &mut ctx);
        }
        for md in &mut m.modifies {
            rewrite_expr_quantifiers(md, &mut ctx);
        }
        for d in &mut m.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e, &mut ctx);
            }
        }
        if (!m.is_included || verify_included)
            && let Some(body) = &mut m.body
        {
            rewrite_stmt_list(body, &mut ctx);
        }
    }
    ctx.unlifted_bodies
}

fn rewrite_var_decl(v: &mut VarDeclHir, ctx: &mut TriggerCtx<'_>) {
    if let Some(def) = &mut v.default {
        rewrite_expr_quantifiers(def, ctx);
    }
}

fn rewrite_pattern(pat: &mut TypedPattern, ctx: &mut TriggerCtx<'_>) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => rewrite_var_decl(v, ctx),
        TypedPattern::Lit(e) => rewrite_expr_quantifiers(e, ctx),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                rewrite_pattern(a, ctx);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            rewrite_pattern(left, ctx);
            rewrite_pattern(right, ctx);
        }
    }
}

fn rewrite_assign_lhs(lhs: &mut TypedAssignLhs, ctx: &mut TriggerCtx<'_>) {
    match lhs {
        TypedAssignLhs::Local(..) => {}
        TypedAssignLhs::Field { receiver, .. } => rewrite_expr_quantifiers(receiver, ctx),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            for i in indices {
                rewrite_expr_quantifiers(i, ctx);
            }
        }
    }
}

fn rewrite_stmt_list(stmts: &mut [TypedStmt], ctx: &mut TriggerCtx<'_>) {
    for s in stmts {
        rewrite_stmt(s, ctx);
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_stmt(stmt: &mut TypedStmt, ctx: &mut TriggerCtx<'_>) {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => rewrite_stmt_list(xs, ctx),
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                rewrite_expr_quantifiers(m, ctx);
            }
            for e in ensures {
                rewrite_expr_quantifiers(&mut e.expr, ctx);
            }
            rewrite_stmt_list(body, ctx);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                rewrite_var_decl(v, ctx);
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            rewrite_expr_quantifiers(e, ctx);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => {
                    rewrite_expr_quantifiers(e, ctx);
                }
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                rewrite_assign_lhs(l, ctx);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    rewrite_expr_quantifiers(e, ctx);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                rewrite_assign_lhs(l, ctx);
            }
            rewrite_expr_quantifiers(predicate, ctx);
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
                rewrite_expr_quantifiers(k, ctx);
            }
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, ctx);
            }
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
            for o in outs {
                rewrite_assign_lhs(o, ctx);
            }
            if let Some(blk) = by_block {
                rewrite_stmt_list(blk, ctx);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            rewrite_expr_quantifiers(e, ctx);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            rewrite_expr_quantifiers(expr, ctx);
            if let Some(blk) = by_block {
                rewrite_stmt_list(blk, ctx);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                rewrite_expr_quantifiers(c, ctx);
            }
            rewrite_stmt_list(then_branch, ctx);
            if let Some(el) = else_branch {
                rewrite_stmt(el, ctx);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                rewrite_expr_quantifiers(g, ctx);
                rewrite_stmt_list(b, ctx);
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
                rewrite_expr_quantifiers(c, ctx);
            }
            for i in invariants {
                rewrite_expr_quantifiers(&mut i.expr, ctx);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    rewrite_expr_quantifiers(e, ctx);
                }
            }
            for m in modifies {
                rewrite_expr_quantifiers(m, ctx);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, ctx);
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
            rewrite_var_decl(var, ctx);
            rewrite_expr_quantifiers(start, ctx);
            if let Some(e) = end {
                rewrite_expr_quantifiers(e, ctx);
            }
            for i in invariants {
                rewrite_expr_quantifiers(&mut i.expr, ctx);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    rewrite_expr_quantifiers(e, ctx);
                }
            }
            for m in modifies {
                rewrite_expr_quantifiers(m, ctx);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, ctx);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            rewrite_expr_quantifiers(scrutinee, ctx);
            for c in cases {
                rewrite_pattern(&mut c.pattern, ctx);
                rewrite_stmt_list(&mut c.body, ctx);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                rewrite_expr_quantifiers(dk, ctx);
            }
            for l in lines {
                rewrite_expr_quantifiers(&mut l.expr, ctx);
                if let Some(lk) = &mut l.op_k {
                    rewrite_expr_quantifiers(lk, ctx);
                }
                for h in &mut l.hints {
                    rewrite_stmt_list(h, ctx);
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
                rewrite_var_decl(b, ctx);
            }
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, ctx);
            }
            for e in ensures {
                rewrite_expr_quantifiers(e, ctx);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, ctx);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            rewrite_expr_quantifiers(expr, ctx);
            if let Some(m) = msg {
                rewrite_expr_quantifiers(m, ctx);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                rewrite_expr_quantifiers(v, ctx);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => rewrite_stmt(inner, ctx),
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_expr_quantifiers(expr: &mut TypedExpr, ctx: &mut TriggerCtx<'_>) {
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
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => rewrite_expr_quantifiers(e, ctx),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            rewrite_expr_quantifiers(left, ctx);
            rewrite_expr_quantifiers(right, ctx);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            rewrite_expr_quantifiers(k, ctx);
            rewrite_expr_quantifiers(left, ctx);
            rewrite_expr_quantifiers(right, ctx);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            rewrite_expr_quantifiers(first, ctx);
            for (_, r) in ops {
                rewrite_expr_quantifiers(r, ctx);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::FpBuiltin(_, _, xs) => {
            for x in xs {
                rewrite_expr_quantifiers(x, ctx);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                rewrite_expr_quantifiers(k, ctx);
                rewrite_expr_quantifiers(v, ctx);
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
                rewrite_var_decl(b, ctx);
            }
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, ctx);
            }
            if let Some(t) = term {
                rewrite_expr_quantifiers(t, ctx);
            }
            if let Some(v) = map_val {
                rewrite_expr_quantifiers(v, ctx);
            }
            for tg in triggers.iter_mut() {
                for t in tg {
                    rewrite_expr_quantifiers(t, ctx);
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
                triggers.extend(select_trigger_groups(
                    &bound,
                    &candidates,
                    false,
                    &HashSet::default(),
                    false,
                    false,
                ));
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            for (_, v) in updates {
                rewrite_expr_quantifiers(v, ctx);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                rewrite_expr_quantifiers(k, ctx);
            }
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, ctx);
            }
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            rewrite_expr_quantifiers(callee, ctx);
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            rewrite_expr_quantifiers(index, ctx);
            rewrite_expr_quantifiers(value, ctx);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            if let Some(s) = start {
                rewrite_expr_quantifiers(s, ctx);
            }
            if let Some(e) = end {
                rewrite_expr_quantifiers(e, ctx);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr_quantifiers(cond, ctx);
            rewrite_expr_quantifiers(then_branch, ctx);
            rewrite_expr_quantifiers(else_branch, ctx);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                rewrite_var_decl(v, ctx);
            }
            for r in rhs {
                rewrite_expr_quantifiers(r, ctx);
            }
            rewrite_expr_quantifiers(body, ctx);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            rewrite_expr_quantifiers(scrutinee, ctx);
            for c in cases {
                rewrite_pattern(&mut c.pattern, ctx);
                rewrite_expr_quantifiers(&mut c.body, ctx);
            }
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            has_induction,
            induction_disabled,
            no_split,
            allow_matching_loop,
            no_matching_loop_rewrite,
            no_auto_triggers,
        } => {
            for b in binders.iter_mut() {
                rewrite_var_decl(b, ctx);
            }
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, ctx);
            }
            rewrite_expr_quantifiers(body, ctx);
            for tg in triggers.iter_mut() {
                for t in tg {
                    rewrite_expr_quantifiers(t, ctx);
                }
            }

            // Normalize range into body: `forall x | R :: B` -> `forall x :: R ==> B`,
            // `exists x | R :: B` -> `exists x :: R && B`.
            if let Some(r) = range.take() {
                let op = match kind {
                    QuantKind::Forall => BinOp::Implies,
                    QuantKind::Exists => BinOp::And,
                };
                **body = bool_binary(op, *r, (**body).clone(), expr.span);
            }

            let flags = QuantTriggerFlags {
                allow_matching_loop: *allow_matching_loop,
                no_matching_loop_rewrite: *no_matching_loop_rewrite,
                no_auto_triggers: *no_auto_triggers,
            };

            // Split quantified conjunctions (`forall`) and disjunctions (`exists`) when `{:split false}` is absent.
            if !*no_split && triggers.is_empty() {
                let mut split_bodies = Vec::new();
                let join_op = match kind {
                    QuantKind::Forall => {
                        collect_forall_conjuncts(body, &mut split_bodies);
                        BinOp::And
                    }
                    QuantKind::Exists => {
                        collect_exists_disjuncts(body, &mut split_bodies);
                        BinOp::Or
                    }
                };
                if split_bodies.len() > 1 {
                    // As in Dafny's CollectAndShareTriggers and CombineSplitQuantifier, use
                    // one quantifier when no matching loop separates the parts. Keep its
                    // original body: splitting A ==> B && C copies the checks of A and
                    // loses B as a guard for the well-formedness of C.
                    {
                        let probe = |flags| {
                            let mut next_id = *ctx.next_local_id;
                            let mut trial = TriggerCtx {
                                next_local_id: &mut next_id,
                                unlifted_bodies: HashMap::default(),
                                ..*ctx
                            };
                            let mut found = (binders.clone(), body.clone(), Vec::new());
                            let (binders, body, triggers) =
                                (&mut found.0, &mut found.1, &mut found.2);
                            finalize_quantifier_triggers(
                                &mut trial, *kind, binders, body, triggers, flags, expr.span,
                            );
                            (found.0, found.2)
                        };
                        let whole = probe(flags);
                        let looping = probe(QuantTriggerFlags {
                            allow_matching_loop: true,
                            ..flags
                        });
                        if whole.0.len() == binders.len()
                            && triggers_key(&whole.1, &whole.0)
                                == triggers_key(&looping.1, &looping.0)
                        {
                            *triggers = whole.1;
                            return;
                        }
                    }
                    let first_fresh = LocalId(*ctx.next_local_id);
                    let mut groups: Vec<(String, Vec<TypedExpr>)> = Vec::new();
                    for mut part_body in split_bodies {
                        let mut part_binders = binders.clone();
                        let mut part_triggers = Vec::new();
                        finalize_quantifier_triggers(
                            ctx,
                            *kind,
                            &mut part_binders,
                            &mut part_body,
                            &mut part_triggers,
                            flags,
                            expr.span,
                        );
                        // A part with a rewritten trigger has its own variable.
                        let is_rewritten = part_binders.len() != binders.len();
                        let key = triggers_key(&part_triggers, &part_binders);
                        let part = TypedExpr {
                            kind: TypedExprKind::Quantifier {
                                kind: *kind,
                                binders: part_binders,
                                range: None,
                                body: Box::new(part_body),
                                triggers: part_triggers,
                                has_induction: *has_induction,
                                induction_disabled: *induction_disabled,
                                no_split: *no_split,
                                allow_matching_loop: *allow_matching_loop,
                                no_matching_loop_rewrite: *no_matching_loop_rewrite,
                                no_auto_triggers: *no_auto_triggers,
                            },
                            ty: Ty::Bool,
                            span: expr.span,
                        };
                        let group =
                            (groups.iter_mut()).find(|(other, _)| !is_rewritten && *other == key);
                        match group {
                            Some((_, parts)) => parts.push(part),
                            None => groups.push((key, vec![part])),
                        }
                    }
                    let join = |l, r| bool_binary(join_op, l, r, expr.span);
                    let parts = groups.into_iter().filter_map(|(_, mut parts)| {
                        let is_joined = parts.len() > 1;
                        for part in &mut parts {
                            if let TypedExprKind::Quantifier { no_split, .. } = &mut part.kind {
                                *no_split = is_joined;
                            }
                        }
                        parts.into_iter().reduce(join)
                    });
                    if let Some(joined) = parts.reduce(join) {
                        let source = std::mem::replace(expr, joined);
                        if let Some(original) = ctx.unlifted_bodies.get_mut(&first_fresh) {
                            original.before_split = Some(Box::new(source));
                        }
                        return;
                    }
                }
            }

            finalize_quantifier_triggers(ctx, *kind, binders, body, triggers, flags, expr.span);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            for p in params {
                rewrite_var_decl(p, ctx);
            }
            for r in requires {
                rewrite_expr_quantifiers(r, ctx);
            }
            for r in reads {
                rewrite_expr_quantifiers(r, ctx);
            }
            rewrite_expr_quantifiers(body, ctx);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            rewrite_stmt(stmt, ctx);
            rewrite_expr_quantifiers(inner, ctx);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, ctx);
            }
            for i in indices {
                rewrite_expr_quantifiers(i, ctx);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                rewrite_expr_quantifiers(d, ctx);
            }
            if let Some(i) = init {
                rewrite_expr_quantifiers(i, ctx);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r), _) => rewrite_expr_quantifiers(r, ctx),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, None, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn bool_binary(op: BinOp, left: TypedExpr, right: TypedExpr, span: Span) -> TypedExpr {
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

fn collect_exists_disjuncts(expr: &TypedExpr, out: &mut Vec<TypedExpr>) {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            collect_exists_disjuncts(left, out);
            collect_exists_disjuncts(right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            out.push(TypedExpr {
                kind: TypedExprKind::Unary {
                    op: UnOp::Not,
                    expr: left.clone(),
                },
                ty: Ty::Bool,
                span: left.span,
            });
            collect_exists_disjuncts(right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let mut r_disjs = Vec::new();
            collect_exists_disjuncts(right, &mut r_disjs);
            if r_disjs.len() > 1 {
                for r in r_disjs {
                    out.push(bool_binary(BinOp::And, (**left).clone(), r, expr.span));
                }
                return;
            }
            let mut l_disjs = Vec::new();
            collect_exists_disjuncts(left, &mut l_disjs);
            if l_disjs.len() > 1 {
                for l in l_disjs {
                    out.push(bool_binary(BinOp::And, l, (**right).clone(), expr.span));
                }
                return;
            }
            out.push(expr.clone());
        }
        _ => out.push(expr.clone()),
    }
}

fn finalize_quantifier_triggers(
    ctx: &mut TriggerCtx<'_>,
    kind: QuantKind,
    binders: &mut Vec<VarDeclHir>,
    body: &mut TypedExpr,
    triggers: &mut Vec<Vec<TypedExpr>>,
    flags: QuantTriggerFlags,
    span: Span,
) {
    let is_synth_induction = binders
        .iter()
        .any(|b| b.is_ghost && (b.name.starts_with("$ind_") || b.name.starts_with("_ind_")));
    if (ctx.manual_triggers && !is_synth_induction)
        || flags.no_auto_triggers
        || !triggers.is_empty()
        || binders.is_empty()
    {
        return;
    }
    let mut bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut cands = Vec::new();
    collect_trigger_candidates(body, &bound, &mut cands);
    let mut lifted_vars = HashSet::default();
    if !flags.no_matching_loop_rewrite && !flags.allow_matching_loop {
        rewrite_matching_loop_arith(
            ctx,
            kind,
            binders,
            &mut bound,
            body,
            &cands,
            &mut lifted_vars,
            span,
        );
        if !lifted_vars.is_empty() {
            cands.clear();
            collect_trigger_candidates(body, &bound, &mut cands);
        }
    }
    triggers.extend(select_trigger_groups(
        &bound,
        &cands,
        flags.allow_matching_loop,
        &lifted_vars,
        has_disjunctive_eq_guard(body, &bound),
        flags.no_matching_loop_rewrite,
    ));
    // The outer consequence axiom for F already fires on F(args). A second
    // trigger on F(i) inside it can instantiate every earlier consequence
    // again. Prefer independent groups when they cover all the binders.
    // Explicit triggers returned above, and a sole recursive group stays.
    if let Some(id) = ctx.recursive_postcondition
        && kind == QuantKind::Forall
        && !flags.allow_matching_loop
        && !flags.no_matching_loop_rewrite
    {
        let independent = |group: &Vec<TypedExpr>| {
            !group.iter().any(
                |term| matches!(term.kind, TypedExprKind::FunctionCall { func, .. } if func == id),
            )
        };
        if triggers.iter().any(independent) {
            triggers.retain(independent);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_matching_loop_arith(
    ctx: &mut TriggerCtx<'_>,
    kind: QuantKind,
    binders: &mut Vec<VarDeclHir>,
    bound: &mut HashSet<LocalId>,
    body: &mut TypedExpr,
    cands: &[(TypedExpr, HashSet<LocalId>)],
    lifted_vars: &mut HashSet<LocalId>,
    span: Span,
) {
    let mut seen_keys = HashSet::default();
    let mut sub_map: HashMap<String, TypedExpr> = HashMap::default();
    let mut eq_guards: Vec<TypedExpr> = Vec::new();

    let mut ids = KeyIds::default();
    let keys: Vec<CandKeys> = cands.iter().map(|(c, _)| ids.cand(c)).collect();
    let cand_has_arith: Vec<bool> = cands
        .iter()
        .map(|(c, _)| uses_matching_loop_arith(c, bound))
        .collect();

    for ((cand, _), cand_keys) in cands.iter().zip(&keys) {
        let cand_args = loop_args(cand);
        if cand_args.is_empty() {
            continue;
        }
        for (((other, _), other_keys), &other_has_arith) in
            cands.iter().zip(&keys).zip(&cand_has_arith)
        {
            if !other_has_arith
                || !is_looping_pair((cand, cand_keys), (other, other_keys), bound, true)
            {
                continue;
            }
            let other_args = loop_args(other);
            if other_args.is_empty() {
                continue;
            }
            for (c_arg, o_arg) in cand_args.iter().zip(other_args.iter()) {
                if let TypedExprKind::Local(v, _) = &c_arg.kind
                    && bound.contains(v)
                    && uses_matching_loop_arith(o_arg, bound)
                {
                    let mut arith_roots = Vec::new();
                    collect_matching_loop_arith_roots(o_arg, bound, &mut arith_roots);
                    for arith in arith_roots {
                        let key = canonical_expr_key(&arith);
                        if !seen_keys.insert(key.clone()) {
                            continue;
                        }
                        let id = LocalId(*ctx.next_local_id);
                        *ctx.next_local_id = ctx.next_local_id.saturating_add(1);
                        let name = format!("_t#{}", id.0);
                        if eq_guards.is_empty() {
                            ctx.unlifted_bodies.insert(
                                id,
                                crate::OriginalQuantifier {
                                    body: body.clone(),
                                    before_split: None,
                                },
                            );
                        }
                        let ty = match &arith.ty {
                            _ if ctx.nat_synonym_checks.contains(&arith.span) => Ty::Nat,
                            Ty::Int | Ty::Nat | Ty::Ordinal => Ty::Int,
                            other => other.clone(),
                        };
                        binders.push(VarDeclHir {
                            id,
                            name: name.clone(),
                            ty: ty.clone(),
                            is_ghost: true,
                            is_assumption: false,
                            is_new: false,
                            is_older: false,
                            default: None,
                            span,
                        });
                        bound.insert(id);
                        lifted_vars.insert(id);
                        let var_expr = TypedExpr {
                            kind: TypedExprKind::Local(id, name),
                            ty,
                            span,
                        };
                        eq_guards.push(bool_binary(BinOp::Eq, var_expr.clone(), arith, span));
                        sub_map.insert(key, var_expr);
                    }
                }
            }
        }
    }

    if eq_guards.is_empty() {
        return;
    }

    subst_expr_by_key_in_place(body, &sub_map);
    if let Some(guard) = eq_guards
        .into_iter()
        .reduce(|l, r| bool_binary(BinOp::And, l, r, span))
    {
        let wrap_op = match kind {
            QuantKind::Forall => BinOp::Implies,
            QuantKind::Exists => BinOp::And,
        };
        *body = bool_binary(wrap_op, guard, body.clone(), span);
    }
}

fn strip_old(mut expr: &TypedExpr) -> &TypedExpr {
    while let TypedExprKind::Old { expr: inner, .. } = &expr.kind {
        expr = inner;
    }
    expr
}

fn call_or_apply_args(expr: &TypedExpr) -> Option<&[TypedExpr]> {
    match &strip_old(expr).kind {
        TypedExprKind::FunctionCall { args, .. } | TypedExprKind::Apply { args, .. } => Some(args),
        _ => None,
    }
}

fn is_looping_candidate(
    cand: (&TypedExpr, &CandKeys),
    all_cands: &[(TypedExpr, HashSet<LocalId>)],
    all_keys: &[CandKeys],
    bound: &HashSet<LocalId>,
    check_index_loops: bool,
) -> bool {
    all_cands
        .iter()
        .zip(all_keys)
        .any(|((other, _), keys)| is_looping_pair(cand, (other, keys), bound, check_index_loops))
}

fn is_looping_pair(
    (cand, cand_keys): (&TypedExpr, &CandKeys),
    (other, other_keys): (&TypedExpr, &CandKeys),
    bound: &HashSet<LocalId>,
    check_index_loops: bool,
) -> bool {
    let same_head = match (&strip_old(cand).kind, &strip_old(other).kind) {
        (
            TypedExprKind::FunctionCall { func, args, .. },
            TypedExprKind::FunctionCall {
                func: o_func,
                args: o_args,
                ..
            },
        ) => {
            func == o_func
                && args.len() == o_args.len()
                && cand_keys.receiver == other_keys.receiver
                && cand_keys.prefix_k == other_keys.prefix_k
        }
        (TypedExprKind::Apply { args, .. }, TypedExprKind::Apply { args: o_args, .. }) => {
            args.len() == o_args.len() && cand_keys.receiver == other_keys.receiver
        }
        (
            TypedExprKind::Index { indices, .. },
            TypedExprKind::Index {
                indices: o_indices, ..
            },
        ) if check_index_loops => {
            indices.len() == o_indices.len() && cand_keys.receiver == other_keys.receiver
        }
        _ => false,
    };
    same_head
        && cand_keys.stripped != other_keys.stripped
        && args_cause_loop(
            loop_args(cand),
            loop_args(other),
            (&cand_keys.args, &other_keys.args),
            bound,
        )
}

/// The call or application arguments, or the indices, of a candidate without its `old` wrappers.
fn loop_args(expr: &TypedExpr) -> &[TypedExpr] {
    match &strip_old(expr).kind {
        TypedExprKind::Index { indices, .. } => indices,
        _ => call_or_apply_args(expr).unwrap_or_default(),
    }
}

fn args_cause_loop(
    cand_args: &[TypedExpr],
    other_args: &[TypedExpr],
    (cand_keys, other_keys): (&[u32], &[u32]),
    bound: &HashSet<LocalId>,
) -> bool {
    let mut has_expanded_bare = false;
    for (i, (c_arg, o_arg)) in cand_args.iter().zip(other_args.iter()).enumerate() {
        if let TypedExprKind::Local(v, _) = &c_arg.kind
            && bound.contains(v)
        {
            let target: HashSet<LocalId> = std::iter::once(*v).collect();
            let mut fv = HashSet::default();
            collect_free_locals(o_arg, &target, &mut fv);
            if !fv.contains(v) {
                return false;
            }
            if !matches!(&o_arg.kind, TypedExprKind::Local(ov, _) if ov == v) {
                has_expanded_bare = true;
            }
        } else if cand_keys[i] != other_keys[i] {
            return false;
        }
    }
    has_expanded_bare
}

fn is_numeric_arith_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Int | Ty::Nat | Ty::Real | Ty::Ordinal | Ty::BitVec(_)
    )
}

/// Excludes `Div`/`Mod`, which Dafny treats as uninterpreted functions and does not lift.
fn is_matching_loop_arith_root(expr: &TypedExpr) -> bool {
    is_numeric_arith_ty(&expr.ty)
        && matches!(
            &expr.kind,
            TypedExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                ..
            } | TypedExprKind::Unary { op: UnOp::Neg, .. }
        )
}

fn collect_matching_loop_arith_roots(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    out: &mut Vec<TypedExpr>,
) {
    if is_matching_loop_arith_root(expr) && uses_matching_loop_arith(expr, bound) {
        out.push(expr.clone());
        return;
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
        | TypedExprKind::Old { expr: e, .. } => collect_matching_loop_arith_roots(e, bound, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_matching_loop_arith_roots(left, bound, out);
            collect_matching_loop_arith_roots(right, bound, out);
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_matching_loop_arith_roots(k, bound, out);
            }
            if let Some(r) = receiver {
                collect_matching_loop_arith_roots(r, bound, out);
            }
            for a in args {
                collect_matching_loop_arith_roots(a, bound, out);
            }
        }
        TypedExprKind::Apply { callee, args } => {
            collect_matching_loop_arith_roots(callee, bound, out);
            for a in args {
                collect_matching_loop_arith_roots(a, bound, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_matching_loop_arith_roots(receiver, bound, out);
            for i in indices {
                collect_matching_loop_arith_roots(i, bound, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::FpBuiltin(_, _, args) => {
            for a in args {
                collect_matching_loop_arith_roots(a, bound, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn subst_expr_by_key_in_place(expr: &mut TypedExpr, sub_map: &HashMap<String, TypedExpr>) {
    let key = canonical_expr_key(expr);
    if let Some(rep) = sub_map.get(&key) {
        let mut out = rep.clone();
        out.span = expr.span;
        *expr = out;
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
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _)
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            subst_expr_by_key_in_place(e, sub_map);
        }
        TypedExprKind::FpBuiltin(_, _, args) => {
            for a in args {
                subst_expr_by_key_in_place(a, sub_map);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            subst_expr_by_key_in_place(left, sub_map);
            subst_expr_by_key_in_place(right, sub_map);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            subst_expr_by_key_in_place(k, sub_map);
            subst_expr_by_key_in_place(left, sub_map);
            subst_expr_by_key_in_place(right, sub_map);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                subst_expr_by_key_in_place(x, sub_map);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            subst_expr_by_key_in_place(len, sub_map);
            subst_expr_by_key_in_place(init, sub_map);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                subst_expr_by_key_in_place(k, sub_map);
                subst_expr_by_key_in_place(v, sub_map);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            for (_, v) in updates {
                subst_expr_by_key_in_place(v, sub_map);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                subst_expr_by_key_in_place(k, sub_map);
            }
            if let Some(r) = receiver {
                subst_expr_by_key_in_place(r, sub_map);
            }
            for a in args {
                subst_expr_by_key_in_place(a, sub_map);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            subst_expr_by_key_in_place(callee, sub_map);
            for a in args {
                subst_expr_by_key_in_place(a, sub_map);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            for i in indices {
                subst_expr_by_key_in_place(i, sub_map);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            subst_expr_by_key_in_place(index, sub_map);
            subst_expr_by_key_in_place(value, sub_map);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            if let Some(s) = start {
                subst_expr_by_key_in_place(s, sub_map);
            }
            if let Some(e) = end {
                subst_expr_by_key_in_place(e, sub_map);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            subst_expr_by_key_in_place(cond, sub_map);
            subst_expr_by_key_in_place(then_branch, sub_map);
            subst_expr_by_key_in_place(else_branch, sub_map);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                subst_expr_by_key_in_place(r, sub_map);
            }
            subst_expr_by_key_in_place(body, sub_map);
        }
        _ => {}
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
                    out.push(bool_binary(BinOp::Implies, (**left).clone(), r, expr.span));
                }
            } else {
                out.push(expr.clone());
            }
        }
        _ => out.push(expr.clone()),
    }
}

/// A such-that assignment checks an existential with the predicate as
/// its body. It has no explicit quantifier node when rewriting statements.
#[must_use]
pub fn choice_triggers(binders: &[VarDeclHir], predicate: &TypedExpr) -> Vec<Vec<TypedExpr>> {
    let bound = binders.iter().map(|b| b.id).collect();
    let mut candidates = Vec::new();
    collect_trigger_candidates(predicate, &bound, &mut candidates);
    select_trigger_groups(
        &bound,
        &candidates,
        false,
        &HashSet::default(),
        has_disjunctive_eq_guard(predicate, &bound),
        false,
    )
}

/// Record `expr` as a trigger candidate if it mentions any bound variable.
fn push_candidate(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    out: &mut Vec<(TypedExpr, HashSet<LocalId>)>,
) {
    let mut vars = HashSet::default();
    collect_free_locals(expr, bound, &mut vars);
    if !vars.is_empty() {
        out.push((expr.clone(), vars));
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
            push_candidate(expr, bound, out);
            collect_trigger_candidates(receiver, bound, out);
            for i in indices {
                collect_trigger_candidates(i, bound, out);
            }
        }
        TypedExprKind::FpBuiltin(_, _, args) => {
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            push_candidate(expr, bound, out);
            collect_trigger_candidates(receiver, bound, out);
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            push_candidate(expr, bound, out);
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
            push_candidate(expr, bound, out);
            collect_trigger_candidates(k, bound, out);
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::DatatypeDestructor { receiver, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver, .. }
        | TypedExprKind::MapMember { receiver, .. }
        | TypedExprKind::Cardinality(receiver)
        | TypedExprKind::Cast { expr: receiver, .. } => {
            if !matches!(expr.kind, TypedExprKind::Cast { .. }) {
                push_candidate(expr, bound, out);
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
            if matches!(expr.kind, TypedExprKind::DatatypeCtor { .. }) {
                push_candidate(expr, bound, out);
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            push_candidate(expr, bound, out);
            collect_trigger_candidates(receiver, bound, out);
            for (_, v) in updates {
                collect_trigger_candidates(v, bound, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            push_candidate(expr, bound, out);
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
            push_candidate(expr, bound, out);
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
                let mut used_let = HashSet::default();
                collect_free_locals(&cand, &let_ids, &mut used_let);
                if used_let.is_empty() {
                    out.push((cand, cvars));
                }
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_trigger_candidates(scrutinee, bound, out);
            for c in cases {
                let mut pat_ids = HashSet::default();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut case_out = Vec::new();
                collect_trigger_candidates(&c.body, bound, &mut case_out);
                for (cand, cvars) in case_out {
                    let mut used_pat = HashSet::default();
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
            push_candidate(expr, bound, out);
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::Binary {
            op: BinOp::Div | BinOp::Mod,
            left,
            right,
        } if matches!(expr.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat) => {
            push_candidate(expr, bound, out);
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
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
        | TypedExprKind::Assigned(inner) => {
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
            push_candidate(expr, bound, out);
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
        TypedExprKind::ConstRef(_, _, Some(r), _) => {
            push_candidate(expr, bound, out);
            collect_trigger_candidates(r, bound, out);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            // A term from an inner quantifier can trigger the outer quantifier
            // if the term does not depend on any inner binder.
            let locals = binders.iter().map(|v| v.id).collect();
            let mut nested = Vec::new();
            for part in range.as_deref().into_iter().chain([body.as_ref()]) {
                collect_trigger_candidates(part, bound, &mut nested);
            }
            out.extend(
                nested
                    .into_iter()
                    .filter(|(term, _)| !contains_bound_var(term, &locals)),
            );
        }
        TypedExprKind::Lambda { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

pub(crate) fn collect_pattern_bound_locals<S: std::hash::BuildHasher>(
    pat: &TypedPattern,
    out: &mut std::collections::HashSet<LocalId, S>,
) {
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

/// Walk a nested statement list; declarations inside it do not leak into `target`.
fn collect_free_locals_scope(
    stmts: &[TypedStmt],
    target: &HashSet<LocalId>,
    out: &mut HashSet<LocalId>,
) {
    let mut inner = target.clone();
    for s in stmts {
        collect_free_locals_stmt(s, &mut inner, out);
    }
}

fn collect_free_locals_defaults(
    vars: &[VarDeclHir],
    target: &HashSet<LocalId>,
    out: &mut HashSet<LocalId>,
) {
    for def in vars.iter().filter_map(|v| v.default.as_ref()) {
        collect_free_locals(def, target, out);
    }
}

fn without_binders(ids: &HashSet<LocalId>, binders: &[VarDeclHir]) -> HashSet<LocalId> {
    let mut remaining = ids.clone();
    for b in binders {
        remaining.remove(&b.id);
    }
    remaining
}

#[allow(clippy::too_many_lines)]
fn collect_free_locals_stmt(
    stmt: &TypedStmt,
    target: &mut HashSet<LocalId>,
    out: &mut HashSet<LocalId>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => collect_free_locals_scope(xs, target, out),
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                collect_free_locals(m, target, out);
            }
            for e in ensures {
                collect_free_locals(&e.expr, target, out);
            }
            collect_free_locals_scope(body, target, out);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            collect_free_locals_defaults(vars, target, out);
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
            prefix_k,
            args,
            outs,
            by_block,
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
            for o in outs {
                collect_free_locals_assign_lhs(o, target, out);
            }
            if let Some(blk) = by_block {
                collect_free_locals_scope(blk, target, out);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            collect_free_locals(e, target, out);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_free_locals(expr, target, out);
            if let Some(blk) = by_block {
                collect_free_locals_scope(blk, target, out);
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
            collect_free_locals_scope(then_branch, target, out);
            if let Some(el) = else_branch {
                let mut inner_e = target.clone();
                collect_free_locals_stmt(el, &mut inner_e, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_free_locals(g, target, out);
                collect_free_locals_scope(b, target, out);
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
                collect_free_locals_scope(b, target, out);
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
                let mut pat_ids = HashSet::default();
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
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                collect_free_locals(dk, target, out);
            }
            for l in lines {
                collect_free_locals(&l.expr, target, out);
                if let Some(lk) = &l.op_k {
                    collect_free_locals(lk, target, out);
                }
                for h in &l.hints {
                    collect_free_locals_scope(h, target, out);
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            collect_free_locals_defaults(binders, target, out);
            let mut inner = without_binders(target, binders);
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
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                collect_free_locals(v, target, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            let mut scoped = target.clone();
            collect_free_locals_stmt(inner, &mut scoped, out);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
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
        | TypedExprKind::Assigned(e)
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
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_free_locals(k, target, out);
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
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. }
        | TypedExprKind::FpBuiltin(_, _, args) => {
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
            collect_free_locals_defaults(vars, target, out);
            for r in rhs {
                collect_free_locals(r, target, out);
            }
            let inner_target = without_binders(target, vars);
            collect_free_locals(body, &inner_target, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_free_locals(scrutinee, target, out);
            for c in cases {
                collect_free_locals_pattern(&c.pattern, target, out);
                let mut pat_ids = HashSet::default();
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
            collect_free_locals_defaults(binders, target, out);
            let inner_target = without_binders(target, binders);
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
            collect_free_locals_defaults(binders, target, out);
            let inner_target = without_binders(target, binders);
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
            collect_free_locals_defaults(params, target, out);
            let inner_target = without_binders(target, params);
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
        TypedExprKind::ConstRef(_, _, Some(r), _) => collect_free_locals(r, target, out),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::ConstRef(_, _, None, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

/// Canonical key IDs of one trigger candidate, built once so that the pairwise loops compare
/// integers instead of serializing terms again. IDs are equal exactly when the keys are equal.
struct CandKeys<'a> {
    /// The whole candidate.
    full: u32,
    /// Labels of the leading `old` wrappers, outermost first.
    old_labels: Vec<&'a Option<String>>,
    /// The candidate without those wrappers.
    stripped: u32,
    /// Function call receiver, applied callee or indexed receiver.
    receiver: Option<u32>,
    prefix_k: Option<u32>,
    /// Keys of [`loop_args`].
    args: Vec<u32>,
}

#[derive(Default)]
struct KeyIds(HashMap<String, u32>);

impl KeyIds {
    fn id(&mut self, expr: &TypedExpr) -> u32 {
        let next = u32::try_from(self.0.len()).unwrap_or(u32::MAX);
        *self.0.entry(canonical_expr_key(expr)).or_insert(next)
    }

    fn cand<'a>(&mut self, expr: &'a TypedExpr) -> CandKeys<'a> {
        let (core, old_labels) = split_old(expr);
        let (receiver, prefix_k) = match &core.kind {
            TypedExprKind::FunctionCall {
                receiver, prefix_k, ..
            } => (receiver.as_deref(), prefix_k.as_deref()),
            TypedExprKind::Apply { callee, .. } => (Some(&**callee), None),
            TypedExprKind::Index { receiver, .. } => (Some(&**receiver), None),
            _ => (None, None),
        };
        CandKeys {
            full: self.id(expr),
            old_labels,
            stripped: self.id(core),
            receiver: receiver.map(|e| self.id(e)),
            prefix_k: prefix_k.map(|e| self.id(e)),
            args: loop_args(core).iter().map(|a| self.id(a)).collect(),
        }
    }

    /// Every strict subterm of the candidate `expr` without its leading `old` wrappers.
    fn strict_subterms(&mut self, expr: &TypedExpr) -> HashSet<u32> {
        let mut out = HashSet::default();
        for_each_subterm_child(strip_old(expr), &mut |c| self.collect_subterms(c, &mut out));
        out
    }

    fn collect_subterms(&mut self, expr: &TypedExpr, out: &mut HashSet<u32>) {
        out.insert(self.id(expr));
        for_each_subterm_child(expr, &mut |c| self.collect_subterms(c, out));
    }
}

/// `expr` without its leading `old` wrappers, and their labels, outermost first.
fn split_old(mut expr: &TypedExpr) -> (&TypedExpr, Vec<&Option<String>>) {
    let mut labels = Vec::new();
    while let TypedExprKind::Old {
        expr: inner,
        at_label,
    } = &expr.kind
    {
        labels.push(at_label);
        expr = inner;
    }
    (expr, labels)
}

/// Whether `inner` is a strict subterm of `outer`, whose [`KeyIds::strict_subterms`] are
/// `outer_subterms`. `old` wrappers must match layer by layer.
fn strictly_contains(outer: &CandKeys, outer_subterms: &HashSet<u32>, inner: &CandKeys) -> bool {
    outer.old_labels == inner.old_labels && outer_subterms.contains(&inner.stripped)
}

/// Visit the direct children that subterm containment looks into.
#[allow(clippy::too_many_lines)]
fn for_each_subterm_child(expr: &TypedExpr, f: &mut dyn FnMut(&TypedExpr)) {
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
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => f(e),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            f(left);
            f(right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            f(k);
            f(left);
            f(right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            f(first);
            for (_, r) in ops {
                f(r);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            f(receiver);
            for e in indices {
                f(e);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            f(receiver);
            f(index);
            f(value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            f(receiver);
            if let Some(s) = start {
                f(s);
            }
            if let Some(e) = end {
                f(e);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                f(k);
            }
            if let Some(r) = receiver {
                f(r);
            }
            for e in args {
                f(e);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            f(callee);
            for e in args {
                f(e);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. } => {
            for e in args {
                f(e);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().for_each(|(k, v)| {
            f(k);
            f(v);
        }),
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            f(receiver);
            for (_, v) in updates {
                f(v);
            }
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for e in rhs {
                f(e);
            }
            f(body);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            f(scrutinee);
            for c in cases {
                f(&c.body);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond);
            f(then_branch);
            f(else_branch);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                f(r);
            }
            for e in indices {
                f(e);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for e in dims {
                f(e);
            }
            if let Some(i) = init {
                f(i);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r), _) => f(r),
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn contains_bound_var(expr: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => bound.contains(id),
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => contains_bound_var(e, bound),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => contains_bound_var(left, bound) || contains_bound_var(right, bound),
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            contains_bound_var(k, bound)
                || contains_bound_var(left, bound)
                || contains_bound_var(right, bound)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            contains_bound_var(first, bound)
                || ops.iter().any(|(_, r)| contains_bound_var(r, bound))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k
                .as_ref()
                .is_some_and(|k| contains_bound_var(k, bound))
                || receiver
                    .as_ref()
                    .is_some_and(|r| contains_bound_var(r, bound))
                || args.iter().any(|a| contains_bound_var(a, bound))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            contains_bound_var(callee, bound) || args.iter().any(|a| contains_bound_var(a, bound))
        }
        TypedExprKind::Index { receiver, indices } => {
            contains_bound_var(receiver, bound)
                || indices.iter().any(|i| contains_bound_var(i, bound))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            contains_bound_var(receiver, bound)
                || contains_bound_var(index, bound)
                || contains_bound_var(value, bound)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            contains_bound_var(receiver, bound)
                || start.as_ref().is_some_and(|s| contains_bound_var(s, bound))
                || end.as_ref().is_some_and(|e| contains_bound_var(e, bound))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            contains_bound_var(cond, bound)
                || contains_bound_var(then_branch, bound)
                || contains_bound_var(else_branch, bound)
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            xs.iter().any(|x| contains_bound_var(x, bound))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| contains_bound_var(k, bound) || contains_bound_var(v, bound)),
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            contains_bound_var(receiver, bound)
                || updates.iter().any(|(_, v)| contains_bound_var(v, bound))
        }
        TypedExprKind::ConstRef(_, _, Some(r), _) => contains_bound_var(r, bound),
        _ => {
            let mut vars = HashSet::default();
            collect_free_locals(expr, bound, &mut vars);
            !vars.is_empty()
        }
    }
}

fn uses_arith_on_bound(expr: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    // Integer Mul, Div and Mod are prelude functions. Prefer a non-arithmetic
    // head to the operation itself, but keep selectors such as a[2*i] on
    // equal footing with b[i]. An interpreted subterm (2*i + 1) still counts.
    if is_integer_arithmetic_application(expr) {
        return contains_bound_var(expr, bound);
    }
    uses_arith_on_bound_inner(expr, bound, true)
}

fn is_integer_arithmetic_application(expr: &TypedExpr) -> bool {
    matches!(
        expr.kind,
        TypedExprKind::Binary {
            op: BinOp::Mul | BinOp::Div | BinOp::Mod,
            ..
        }
    ) && matches!(expr.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat)
}

fn uses_matching_loop_arith(expr: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    uses_arith_on_bound_inner(expr, bound, false)
}

#[allow(clippy::too_many_lines)]
fn uses_arith_on_bound_inner(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    selecting_trigger: bool,
) -> bool {
    let rec =
        |e: &TypedExpr, b: &HashSet<LocalId>| uses_arith_on_bound_inner(e, b, selecting_trigger);
    match &expr.kind {
        TypedExprKind::Binary { left, right, .. }
            if selecting_trigger && is_integer_arithmetic_application(expr) =>
        {
            rec(left, bound) || rec(right, bound)
        }
        TypedExprKind::Binary {
            op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod),
            left,
            right,
        } if is_numeric_arith_ty(&expr.ty)
            && (selecting_trigger || !matches!(op, BinOp::Div | BinOp::Mod)) =>
        {
            contains_bound_var(left, bound)
                || contains_bound_var(right, bound)
                || rec(left, bound)
                || rec(right, bound)
        }
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => contains_bound_var(inner, bound) || rec(inner, bound),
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => rec(e, bound),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => rec(left, bound) || rec(right, bound),
        TypedExprKind::ChainedRel { first, ops } => {
            rec(first, bound) || ops.iter().any(|(_, r)| rec(r, bound))
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            rec(k, bound) || rec(left, bound) || rec(right, bound)
        }
        TypedExprKind::Index { receiver, indices } => {
            rec(receiver, bound) || indices.iter().any(|i| rec(i, bound))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => rec(receiver, bound) || rec(index, bound) || rec(value, bound),
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            rec(receiver, bound)
                || start.as_ref().is_some_and(|s| rec(s, bound))
                || end.as_ref().is_some_and(|e| rec(e, bound))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k.as_ref().is_some_and(|k| rec(k, bound))
                || receiver.as_ref().is_some_and(|r| rec(r, bound))
                || args.iter().any(|a| rec(a, bound))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            rec(callee, bound) || args.iter().any(|a| rec(a, bound))
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. }
        | TypedExprKind::Unchanged { exprs: args, .. }
        | TypedExprKind::FpBuiltin(_, _, args) => args.iter().any(|a| rec(a, bound)),
        TypedExprKind::MapDisplay { entries, .. } => {
            entries.iter().any(|(k, v)| rec(k, bound) || rec(v, bound))
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => rec(receiver, bound) || updates.iter().any(|(_, v)| rec(v, bound)),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => rec(cond, bound) || rec(then_branch, bound) || rec(else_branch, bound),
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            if rhs.iter().any(|r| rec(r, bound)) {
                return true;
            }
            rec(body, &without_binders(bound, vars))
        }
        TypedExprKind::Match { scrutinee, cases } => {
            if rec(scrutinee, bound) {
                return true;
            }
            cases.iter().any(|c| {
                let mut pat_ids = HashSet::default();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut inner_bound = bound.clone();
                inner_bound.retain(|id| !pat_ids.contains(id));
                rec(&c.body, &inner_bound)
            })
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            receiver.as_ref().is_some_and(|r| rec(r, bound))
                || indices.iter().any(|i| rec(i, bound))
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter().any(|d| rec(d, bound)) || init.as_ref().is_some_and(|i| rec(i, bound))
        }
        TypedExprKind::ConstRef(_, _, Some(r), _) => rec(r, bound),
        TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None, _)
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

fn has_disjunctive_eq_guard_in_lhs(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    under_or: bool,
) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            has_disjunctive_eq_guard_in_lhs(left, bound, true)
                || has_disjunctive_eq_guard_in_lhs(right, bound, true)
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            has_disjunctive_eq_guard_in_lhs(left, bound, under_or)
                || has_disjunctive_eq_guard_in_lhs(right, bound, under_or)
        }
        TypedExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } if under_or => {
            matches!(&left.kind, TypedExprKind::Local(id, _) if bound.contains(id))
                || matches!(&right.kind, TypedExprKind::Local(id, _) if bound.contains(id))
        }
        _ => false,
    }
}

fn has_disjunctive_eq_guard(body: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    let TypedExprKind::Binary {
        op: BinOp::Implies,
        left,
        ..
    } = &body.kind
    else {
        return false;
    };
    has_disjunctive_eq_guard_in_lhs(left, bound, false)
}

fn is_field_trigger(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::FieldRead { .. } | TypedExprKind::ArrayLength { .. } => true,
        TypedExprKind::Old { expr, .. } => is_field_trigger(expr),
        _ => false,
    }
}

pub(crate) fn write_canonical_expr_key(out: &mut String, expr: &TypedExpr) {
    let mut binders = Vec::new();
    write_expr_key(out, expr, &mut binders);
}

/// The type arguments of the owner of a const or function; nothing if the owner is not generic.
fn write_owner_args_key(out: &mut String, owner_args: &[Ty]) {
    if !owner_args.is_empty() {
        out.push('<');
        write_ty_list_key(out, owner_args);
        out.push('>');
    }
}

fn write_ty_list_key(out: &mut String, tys: &[Ty]) {
    for (i, t) in tys.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_ty_key(out, t);
    }
}

fn write_comma_exprs_key(out: &mut String, exprs: &[TypedExpr], binders: &mut Vec<LocalId>) {
    for (i, e) in exprs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_expr_key(out, e, binders);
    }
}

/// Write `;`-terminated statements, dropping their declarations from `binders` afterwards.
fn write_scoped_stmts_key(out: &mut String, stmts: &[TypedStmt], binders: &mut Vec<LocalId>) {
    let saved = binders.len();
    for s in stmts {
        write_stmt_key(out, s, binders);
        out.push(';');
    }
    binders.truncate(saved);
}

#[allow(clippy::too_many_lines)]
fn write_ty_key(out: &mut String, ty: &Ty) {
    match ty {
        Ty::Bool => out.push('B'),
        Ty::Int => out.push('I'),
        Ty::Nat => out.push('N'),
        Ty::Real => out.push('R'),
        Ty::Fp32 => out.push_str("F32"),
        Ty::Fp64 => out.push_str("F64"),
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
            write_ty_list_key(out, ts);
            out.push(')');
        }
        Ty::Ghost(t) => {
            out.push_str("Ghost<");
            write_ty_key(out, t);
            out.push('>');
        }
        Ty::Arrow { kind, params, ret } => {
            let _ = write!(out, "Fn({kind:?},");
            write_ty_list_key(out, params);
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
    if v.is_new {
        out.push('n');
    }
    if v.is_older {
        out.push('o');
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
            write_ty_list_key(out, type_args);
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
            write_scoped_stmts_key(out, xs, binders);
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
            prefix_k,
            args,
            outs,
            by_block,
            ..
        } => {
            let _ = write!(out, "mcall({}[", method.0);
            write_ty_list_key(out, type_args);
            out.push_str("](");
            if let Some(k) = prefix_k {
                out.push('#');
                write_expr_key(out, k, binders);
                out.push('#');
            }
            if let Some(r) = receiver {
                write_expr_key(out, r, binders);
                out.push('.');
            }
            write_comma_exprs_key(out, args, binders);
            out.push_str(")->");
            for (i, o) in outs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_assign_lhs_key(out, o, binders);
            }
            out.push(')');
            if let Some(blk) = by_block {
                out.push_str("by{");
                write_scoped_stmts_key(out, blk, binders);
                out.push('}');
            }
        }
        TypedStmtKind::Modify {
            frames,
            is_block_start,
        } => {
            let _ = write!(out, "modify({is_block_start};");
            write_comma_exprs_key(out, frames, binders);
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
            write_scoped_stmts_key(out, then_branch, binders);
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
                write_scoped_stmts_key(out, b, binders);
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
                write_scoped_stmts_key(out, b, binders);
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
                write_scoped_stmts_key(out, b, binders);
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
                write_scoped_stmts_key(out, &c.body, binders);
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
            is_calc_step: _,
            is_contradiction: _,
            from_by_block: _,
            error_message: _,
        } => {
            let _ = write!(out, "assert({label:?},{is_split_here},{is_focus},");
            write_expr_key(out, expr, binders);
            if let Some(blk) = by_block {
                out.push_str("by{");
                write_scoped_stmts_key(out, blk, binders);
                out.push('}');
            }
            out.push(')');
        }
        TypedStmtKind::Assume {
            expr, assume_wf, ..
        } => {
            let _ = write!(out, "assume({assume_wf},");
            write_expr_key(out, expr, binders);
            out.push(')');
        }
        TypedStmtKind::AssumeWf { expr } => {
            out.push_str("assume_wf(");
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
        TypedStmtKind::Hide { .. } => out.push_str("hide;"),
        TypedStmtKind::ConstructorDivider => out.push_str("new;"),
        TypedStmtKind::Reveal {
            targets,
            consts,
            labels,
        } => {
            out.push_str("reveal(");
            for t in targets {
                let _ = write!(out, "{},", t.0);
            }
            for c in consts {
                write_expr_key(out, c, binders);
                out.push(',');
            }
            for l in labels {
                let _ = write!(out, "{l},");
            }
            out.push(')');
        }
        TypedStmtKind::Calc {
            default_op,
            default_op_k,
            lines,
        } => {
            let _ = write!(out, "calc({default_op:?},");
            if let Some(dk) = default_op_k {
                out.push('#');
                write_expr_key(out, dk, binders);
                out.push('#');
            }
            for l in lines {
                let _ = write!(out, "{:?}:", l.op);
                if let Some(lk) = &l.op_k {
                    out.push('#');
                    write_expr_key(out, lk, binders);
                    out.push('#');
                }
                write_expr_key(out, &l.expr, binders);
                for h in &l.hints {
                    out.push('{');
                    write_scoped_stmts_key(out, h, binders);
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
                write_scoped_stmts_key(out, b, binders);
                out.push('}');
            }
            binders.truncate(saved);
            out.push(')');
        }
        TypedStmtKind::Return { values } => {
            write_expr_list_key(out, "ret", values, binders);
        }
        TypedStmtKind::Break { label, count } => {
            let _ = write!(out, "break({label:?},{count})");
        }
        TypedStmtKind::Continue { label, count } => {
            let _ = write!(out, "cont({label:?},{count})");
        }
        TypedStmtKind::Label { label, stmt: inner } => {
            let _ = write!(out, "lbl({label}:");
            let saved = binders.len();
            write_stmt_key(out, inner, binders);
            binders.truncate(saved);
            out.push(')');
        }
        TypedStmtKind::Print(args) | TypedStmtKind::Yield(args) => {
            write_expr_list_key(out, "print", args, binders);
        }
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            out.push_str("opaque(");
            for m in modifies {
                write_expr_key(out, m, binders);
            }
            for e in ensures {
                write_spec_clause_key(out, e, binders);
            }
            out.push('{');
            write_scoped_stmts_key(out, body, binders);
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

/// A text that is equal for equal triggers.
fn triggers_key(triggers: &[Vec<TypedExpr>], binders: &[VarDeclHir]) -> String {
    let mut binders: Vec<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut key = String::new();
    for trigger in triggers {
        key.push('{');
        for term in trigger {
            write_expr_key(&mut key, term, &mut binders);
            key.push(',');
        }
        key.push('}');
    }
    key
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
        TypedExprKind::ApproxLit { text, is_neg } => {
            let _ = write!(out, "a:{is_neg}:{text}");
        }
        TypedExprKind::FpConst(k, c) => {
            let _ = write!(out, "fpc:{k:?}:{c:?}");
        }
        TypedExprKind::FpBuiltin(k, op, args) => {
            let _ = write!(out, "fpb:{k:?}:{op:?}(");
            for a in args {
                write_expr_key(out, a, binders);
                out.push(',');
            }
            out.push(')');
        }
        TypedExprKind::CharLit(s, raw) => {
            let _ = write!(out, "c:{s:?}:{raw:?}");
        }
        TypedExprKind::StringLit(s, raw) => {
            let _ = write!(out, "s:{s:?}:{raw:?}");
        }
        TypedExprKind::Local(id, _) => write_local_ref_key(out, *id, binders),
        TypedExprKind::ConstRef(id, _, receiver, owner_args) => {
            let _ = write!(out, "K{}", id.0);
            write_owner_args_key(out, owner_args);
            if let Some(r) = receiver {
                out.push('(');
                write_expr_key(out, r, binders);
                out.push(')');
            }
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
                write_comma_exprs_key(out, tg, binders);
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
            write_ty_list_key(out, type_args);
            out.push_str("](");
            write_comma_exprs_key(out, args, binders);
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
            at_label,
            func,
            owner_args,
            type_args,
            receiver,
            prefix_k,
            args,
        } => {
            let _ = write!(out, "call({}", func.0);
            write_owner_args_key(out, owner_args);
            if let Some(l) = at_label {
                let _ = write!(out, "@{l}");
            }
            out.push('[');
            write_ty_list_key(out, type_args);
            out.push_str("](");
            if let Some(k) = prefix_k {
                out.push('#');
                write_expr_key(out, k, binders);
                out.push('#');
            }
            if let Some(r) = receiver {
                write_expr_key(out, r, binders);
                out.push('.');
            }
            write_comma_exprs_key(out, args, binders);
            out.push_str("))");
        }
        TypedExprKind::PrefixEq {
            k,
            left,
            right,
            is_neq,
        } => {
            let _ = write!(out, "peq({is_neq},");
            write_expr_key(out, k, binders);
            out.push(',');
            write_expr_key(out, left, binders);
            out.push(',');
            write_expr_key(out, right, binders);
            out.push(')');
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
            write_comma_exprs_key(out, rhs, binders);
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
            induction_disabled,
            no_split,
            allow_matching_loop,
            no_matching_loop_rewrite,
            no_auto_triggers,
        } => {
            let _ = write!(
                out,
                "q({kind:?},{has_induction},{induction_disabled},{no_split},{allow_matching_loop},{no_matching_loop_rewrite},{no_auto_triggers},["
            );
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
                write_comma_exprs_key(out, tg, binders);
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
        TypedExprKind::Assigned(e) => {
            out.push_str("assigned(");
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
            write_comma_exprs_key(out, indices, binders);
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
            write_ty_list_key(out, type_args);
            out.push_str("](");
            write_comma_exprs_key(out, args, binders);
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
            write_comma_exprs_key(out, dims, binders);
            out.push(']');
            if let Some(i) = init {
                out.push('=');
                write_expr_key(out, i, binders);
            }
            out.push(')');
        }
        TypedExprKind::Unchanged { at_label, exprs } => {
            let _ = write!(out, "unch({at_label:?},");
            write_comma_exprs_key(out, exprs, binders);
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
    write_comma_exprs_key(out, exprs, binders);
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
    write_comma_exprs_key(out, args, binders);
    out.push_str("])");
}

#[allow(clippy::too_many_lines)]
fn select_trigger_groups(
    bound: &HashSet<LocalId>,
    candidates: &[(TypedExpr, HashSet<LocalId>)],
    allow_matching_loop: bool,
    lifted_vars: &HashSet<LocalId>,
    keep_field_triggers: bool,
    check_index_loops: bool,
) -> Vec<Vec<TypedExpr>> {
    if bound.is_empty() || candidates.is_empty() {
        return Vec::new();
    }
    let mut ids = KeyIds::default();
    let keys: Vec<CandKeys> = candidates.iter().map(|(c, _)| ids.cand(c)).collect();
    let subterms: Vec<HashSet<u32>> = candidates
        .iter()
        .map(|(c, _)| ids.strict_subterms(c))
        .collect();
    let has_arith: Vec<bool> = candidates
        .iter()
        .map(|(c, _)| uses_arith_on_bound(c, bound))
        .collect();
    let effective_index_loops = check_index_loops
        && !allow_matching_loop
        && candidates
            .iter()
            .zip(&keys)
            .zip(&has_arith)
            .any(|(((c, vars), k), &arith)| {
                bound.iter().all(|b| vars.contains(b))
                    && !arith
                    && !is_looping_candidate((c, k), candidates, &keys, bound, true)
            });
    let prefer_field_triggers = keep_field_triggers || effective_index_loops;
    let base_looping: Vec<bool> = candidates
        .iter()
        .zip(&keys)
        .map(|((c, _), k)| {
            !allow_matching_loop
                && is_looping_candidate((c, k), candidates, &keys, bound, effective_index_loops)
        })
        .collect();
    let looping: Vec<bool> = (0..candidates.len())
        .map(|i| {
            let is_div_mod = matches!(
                candidates[i].0.kind,
                TypedExprKind::Binary {
                    op: BinOp::Div | BinOp::Mod,
                    ..
                }
            );
            base_looping[i]
                || (!allow_matching_loop
                    && is_div_mod
                    && (0..candidates.len()).any(|j| {
                        base_looping[j] && strictly_contains(&keys[i], &subterms[i], &keys[j])
                    }))
        })
        .collect();
    let indexed: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> =
        candidates.iter().enumerate().collect();

    // Filter out outer expressions that strictly contain simpler non-arithmetic, non-looping
    // sub-candidates whose union covers the same bound variables (matching Dafny FilterMoreSpecificCandidates).
    let general_candidates: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = indexed
        .iter()
        .copied()
        .filter(|(i, (t, vars))| {
            let mut sub_cov = HashSet::default();
            for (j, (sub, sv)) in &indexed {
                if (looping[*i] || !looping[*j])
                    && (prefer_field_triggers || is_field_trigger(t) || !is_field_trigger(sub))
                    && strictly_contains(&keys[*i], &subterms[*i], &keys[*j])
                    && !has_arith[*j]
                {
                    sub_cov.extend(sv.iter().copied());
                }
            }
            !vars.iter().all(|v| sub_cov.contains(v))
        })
        .collect();
    let cand_pool = if general_candidates.is_empty() {
        indexed
    } else {
        general_candidates
    };
    // Cardinality is an independent candidate. A length observation can
    // instantiate a nonempty-row contract even without a membership term.
    let pool: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = cand_pool
        .iter()
        .copied()
        .filter(|(i, (_, vars))| !looping[*i] && bound.iter().all(|b| vars.contains(b)))
        .collect();

    if !pool.is_empty() {
        let all_terms: Vec<(usize, &TypedExpr)> = pool.iter().map(|(i, (t, _))| (*i, t)).collect();
        let no_arith: Vec<(usize, &TypedExpr)> = all_terms
            .iter()
            .copied()
            .filter(|(i, _)| !has_arith[*i])
            .collect();
        let no_arith = if no_arith.is_empty() {
            all_terms
        } else {
            no_arith
        };
        let filtered = if prefer_field_triggers {
            no_arith
        } else {
            let non_field: Vec<(usize, &TypedExpr)> = no_arith
                .iter()
                .copied()
                .filter(|(_, t)| !is_field_trigger(t))
                .collect();
            if non_field.is_empty() {
                no_arith
            } else {
                non_field
            }
        };
        let chosen: Vec<(usize, &TypedExpr)> = filtered
            .iter()
            .copied()
            .filter(|(i, _)| {
                !filtered
                    .iter()
                    .any(|(j, _)| strictly_contains(&keys[*i], &subterms[*i], &keys[*j]))
            })
            .collect();

        let mut seen = HashSet::default();
        let mut groups = Vec::new();
        for (i, term) in chosen {
            if seen.insert(keys[i].full) {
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
    let minimal_cands: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = cand_pool
        .iter()
        .copied()
        .filter(|(i, (_, vars))| {
            !cand_pool.iter().any(|(j, (_, ov))| {
                (looping[*i] || !looping[*j])
                    && ov == vars
                    && strictly_contains(&keys[*i], &subterms[*i], &keys[*j])
            })
        })
        .collect();
    let active = if minimal_cands.is_empty() {
        cand_pool
    } else {
        minimal_cands
    };
    let non_looping: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = active
        .iter()
        .copied()
        .filter(|(i, _)| !looping[*i])
        .collect();

    // Apply the same arithmetic preference as for single-term triggers
    // to complete multi-term covers. In particular a pattern on r[j-1]
    // can feed the recursive consequence axiom back into itself when
    // the direct reads s[i] and s[j] already cover the quantifier.
    // Retain all direct alternatives and fall back to the original terms
    // if any binder cannot be covered without arithmetic.
    let direct: Vec<_> = non_looping
        .iter()
        .copied()
        .filter(|(i, _)| !has_arith[*i])
        .collect();
    if direct.len() != non_looping.len()
        && let Some(groups) = greedy_trigger_cover(bound, &direct, lifted_vars)
    {
        return groups;
    }
    if let Some(groups) = greedy_trigger_cover(bound, &non_looping, lifted_vars) {
        return groups;
    }
    if !lifted_vars.is_empty()
        && let Some(groups) = greedy_trigger_cover(bound, &active, lifted_vars)
    {
        return groups;
    }
    Vec::new()
}

/// A minimal trigger needs one term for each binder.
///
/// Keep alternative reads because a caller can supply only one of them.
fn singleton_trigger_covers(
    bound: &HashSet<LocalId>,
    active: &[(usize, &(TypedExpr, HashSet<LocalId>))],
    lifted_vars: &HashSet<LocalId>,
) -> Option<Vec<Vec<TypedExpr>>> {
    let mut seen = HashSet::default();
    let mut terms: Vec<_> = active
        .iter()
        .rev()
        .filter_map(|(_, (term, vars))| {
            let binder = *vars.iter().next()?;
            seen.insert(canonical_expr_key(term))
                .then_some((binder, term))
        })
        .collect();
    // Keep reverse source order, starting with fresh matching-loop binders.
    terms.sort_by_key(|(v, _)| !lifted_vars.contains(v));
    let groups =
        bayleaf_resolve::passes::triggers::singleton_covers(bound.len(), terms.into_iter());
    if groups.is_empty() {
        return None;
    }
    Some(
        groups
            .into_iter()
            .map(|group| group.into_iter().cloned().collect())
            .collect(),
    )
}

fn greedy_trigger_cover(
    bound: &HashSet<LocalId>,
    active: &[(usize, &(TypedExpr, HashSet<LocalId>))],
    lifted_vars: &HashSet<LocalId>,
) -> Option<Vec<Vec<TypedExpr>>> {
    if active.iter().all(|(_, (_, vars))| vars.len() == 1) {
        return singleton_trigger_covers(bound, active, lifted_vars);
    }
    let mut covered = HashSet::default();
    let mut selected = Vec::new();
    while covered.len() < bound.len() {
        let best = active
            .iter()
            .filter(|(_, (_, vars))| vars.iter().any(|v| !covered.contains(v)))
            .max_by_key(|(_, (t, vars))| {
                (
                    vars.iter().filter(|v| !covered.contains(*v)).count(),
                    !uses_arith_on_bound(t, bound),
                    vars.iter().any(|v| lifted_vars.contains(v)),
                )
            });
        let (_, (term, vars)) = best?;
        selected.push(term.clone());
        covered.extend(vars.iter().copied());
    }
    if selected.is_empty() {
        None
    } else {
        Some(vec![selected])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expr(kind: TypedExprKind) -> TypedExpr {
        TypedExpr {
            kind,
            ty: Ty::Int,
            span: Span::dummy(),
        }
    }

    fn local(id: u32) -> TypedExpr {
        expr(TypedExprKind::Local(LocalId(id), format!("x{id}")))
    }

    fn apply(f: u32, args: Vec<TypedExpr>) -> TypedExpr {
        expr(TypedExprKind::Apply {
            callee: Box::new(local(f)),
            args,
        })
    }

    fn old(label: Option<&str>, e: TypedExpr) -> TypedExpr {
        expr(TypedExprKind::Old {
            at_label: label.map(str::to_owned),
            expr: Box::new(e),
        })
    }

    #[test]
    fn strict_containment_matches_old_wrappers_layer_by_layer() {
        let inner = apply(1, vec![local(0)]);
        let outer = apply(2, vec![inner.clone()]);
        let terms = [
            inner.clone(),
            outer.clone(),
            old(None, inner.clone()),
            old(None, outer.clone()),
            old(Some("L"), outer),
            old(None, old(None, inner)),
        ];
        let mut ids = KeyIds::default();
        let keys: Vec<CandKeys> = terms.iter().map(|t| ids.cand(t)).collect();
        let subterms: Vec<HashSet<u32>> = terms.iter().map(|t| ids.strict_subterms(t)).collect();
        let mut pairs = Vec::new();
        for (i, o) in keys.iter().enumerate() {
            for (j, n) in keys.iter().enumerate() {
                if strictly_contains(o, &subterms[i], n) {
                    pairs.push((i, j));
                }
            }
        }
        assert_eq!(pairs, [(1, 0), (3, 2)]);
    }

    #[test]
    fn deeply_nested_candidates_select_the_innermost_term() {
        let bound: HashSet<LocalId> = std::iter::once(LocalId(0)).collect();
        let mut term = local(0);
        let mut candidates = Vec::new();
        for _ in 0..120 {
            term = apply(1, vec![term]);
            candidates.push((term.clone(), bound.clone()));
        }
        // Outermost first, so that the result does not come from the candidate order.
        candidates.reverse();
        let groups =
            select_trigger_groups(&bound, &candidates, true, &HashSet::default(), false, false);
        assert_eq!(groups.len(), 1);
        assert_eq!(groups[0].len(), 1);
        assert_eq!(
            canonical_expr_key(&groups[0][0]),
            canonical_expr_key(&apply(1, vec![local(0)]))
        );
    }

    #[test]
    fn integer_prelude_applications_do_not_disqualify_enclosing_triggers() {
        let bound: HashSet<LocalId> = std::iter::once(LocalId(0)).collect();
        let arith = |op, left| {
            expr(TypedExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(expr(TypedExprKind::IntLit("2".to_owned()))),
            })
        };
        for op in [BinOp::Mul, BinOp::Div, BinOp::Mod] {
            let arg = arith(op, local(0));
            assert!(uses_arith_on_bound(&arg, &bound));
            assert!(!uses_arith_on_bound(&apply(1, vec![arg]), &bound));
            let offset = arith(op, arith(BinOp::Add, local(0)));
            assert!(uses_arith_on_bound(&apply(1, vec![offset]), &bound));
        }
    }

    #[test]
    fn matching_loop_arith_lifts_add_sub_but_excludes_div_mod() {
        let int_expr = |kind| TypedExpr {
            kind,
            ty: Ty::Int,
            span: Span::dummy(),
        };
        let i = int_expr(TypedExprKind::Local(LocalId(0), "i".to_owned()));
        let two = int_expr(TypedExprKind::IntLit("2".to_owned()));
        let bound: HashSet<LocalId> = std::iter::once(LocalId(0)).collect();
        for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
            let arith = int_expr(TypedExprKind::Binary {
                op,
                left: Box::new(i.clone()),
                right: Box::new(two.clone()),
            });
            assert!(
                is_matching_loop_arith_root(&arith),
                "expected {op:?} to be lifted"
            );
            let mut roots = Vec::new();
            collect_matching_loop_arith_roots(&arith, &bound, &mut roots);
            assert_eq!(roots.len(), 1, "expected root for {op:?}");
        }
        for op in [BinOp::Div, BinOp::Mod] {
            let arith = int_expr(TypedExprKind::Binary {
                op,
                left: Box::new(i.clone()),
                right: Box::new(two.clone()),
            });
            assert!(
                !is_matching_loop_arith_root(&arith),
                "expected {op:?} to stay unlifted"
            );
            let mut roots = Vec::new();
            collect_matching_loop_arith_roots(&arith, &bound, &mut roots);
            assert!(roots.is_empty(), "expected no root for {op:?}");
        }
    }
}
