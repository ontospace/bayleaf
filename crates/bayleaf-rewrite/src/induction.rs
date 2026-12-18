use std::collections::{HashMap, HashSet};

use bayleaf_resolve::{
    DefId, FunctionHir, LocalId, MethodHir, ResolvedProgram, Ty, TypedAssignLhs, TypedAssignRhs,
    TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir,
};
use bayleaf_syntax::{BinOp, MethodKind, QuantKind};

use crate::triggers::{canonical_expr_key, collect_pattern_bound_locals};

/// Inject automatic well-founded induction hypotheses into bodyless lemmas matching Dafny 4.11.0.
pub fn inject_lemma_induction(
    prog: &mut ResolvedProgram,
    manual_only: bool,
    induction_mode: Option<u8>,
) {
    let mut next_id = crate::next_local_id_for_program(prog);
    inject_lemma_induction_with_id(prog, manual_only, induction_mode, &mut next_id);
    prog.next_local_id = next_id;
}

pub(crate) fn inject_lemma_induction_with_id(
    prog: &mut ResolvedProgram,
    manual_only: bool,
    induction_mode: Option<u8>,
    next_id: &mut u32,
) {
    if manual_only || induction_mode == Some(0) {
        return;
    }
    let force_all = induction_mode == Some(3);
    let recursive_fns: HashSet<DefId> = prog
        .functions
        .iter()
        .filter(|f| f.is_recursive)
        .map(|f| f.id)
        .collect();
    let rec_fn_dec_indices = collect_rec_fn_dec_indices(&prog.functions);
    let method_scc: HashMap<DefId, Option<usize>> =
        prog.methods.iter().map(|m| (m.id, m.scc_id)).collect();
    let codatatypes: HashSet<DefId> = prog
        .datatypes
        .iter()
        .filter(|d| d.is_codatatype)
        .map(|d| d.id)
        .collect();
    for m in &mut prog.methods {
        if m.kind != MethodKind::Lemma
            || m.induction_disabled
            || m.ensures.is_empty()
            || m.body.is_none()
            || !m.returns.is_empty()
            || !m.modifies.is_empty()
            || m.decreases
                .iter()
                .any(|d| matches!(d, TypedDecreases::Star(_)))
        {
            continue;
        }
        let body_empty = m.body.as_ref().is_some_and(Vec::is_empty);
        if !body_empty
            && m.induction_vars.is_empty()
            && m.body.as_ref().is_some_and(|b| {
                stmts_call_self_or_scc(b, m.id, m.scc_id, &method_scc)
                    && !stmts_has_empty_if_branch(b)
            })
        {
            continue;
        }
        let mut rec_arg_locals = HashSet::new();
        let mut prefix_k_locals = HashSet::new();
        let mut has_rec_call = m.is_recursive;
        for req in &m.requires {
            collect_prefix_k_locals(&req.expr, &mut prefix_k_locals);
            has_rec_call |= collect_rec_call_locals(
                &req.expr,
                &recursive_fns,
                &rec_fn_dec_indices,
                &mut rec_arg_locals,
            );
        }
        for ens in &m.ensures {
            collect_prefix_k_locals(&ens.expr, &mut prefix_k_locals);
            has_rec_call |= collect_rec_call_locals(
                &ens.expr,
                &recursive_fns,
                &rec_fn_dec_indices,
                &mut rec_arg_locals,
            );
        }
        if !force_all && !has_rec_call && m.induction_vars.is_empty() {
            continue;
        }
        if let Some(ih) = build_induction_assumption(
            m,
            &recursive_fns,
            &codatatypes,
            &prefix_k_locals,
            &rec_arg_locals,
            force_all,
            next_id,
        ) && let Some(body) = &mut m.body
        {
            body.insert(0, ih);
        }
    }
}

fn collect_rec_fn_dec_indices(functions: &[FunctionHir]) -> HashMap<DefId, Vec<usize>> {
    let mut rec_fn_dec_indices = HashMap::new();
    for f in functions {
        if !f.is_recursive {
            continue;
        }
        if !f.decreases.is_empty() {
            let mut dec_locals = HashSet::new();
            for d in &f.decreases {
                if let TypedDecreases::Expr(e) = d {
                    collect_all_locals(e, &mut dec_locals);
                }
            }
            let indices: Vec<usize> = f
                .params
                .iter()
                .enumerate()
                .filter_map(|(i, p)| dec_locals.contains(&p.id).then_some(i))
                .collect();
            if !indices.is_empty() {
                rec_fn_dec_indices.insert(f.id, indices);
            }
        } else if let Some(body) = &f.body {
            let mut changed = Vec::new();
            collect_changed_self_call_param_indices(body, f.id, &f.params, &mut changed);
            if !changed.is_empty() {
                changed.sort_unstable();
                changed.dedup();
                rec_fn_dec_indices.insert(f.id, changed);
            }
        }
    }
    rec_fn_dec_indices
}

#[allow(clippy::too_many_lines)]
fn collect_changed_self_call_param_indices(
    expr: &TypedExpr,
    target_fn: DefId,
    fn_params: &[VarDeclHir],
    out: &mut Vec<usize>,
) {
    if let TypedExprKind::FunctionCall { func, args, .. } = &expr.kind
        && *func == target_fn
    {
        for (i, (p, a)) in fn_params.iter().zip(args.iter()).enumerate() {
            if !matches!(&a.kind, TypedExprKind::Local(id, _) if *id == p.id) {
                out.push(i);
            }
        }
    }
    let mut go =
        |e: &TypedExpr| collect_changed_self_call_param_indices(e, target_fn, fn_params, out);
    match &expr.kind {
        TypedExprKind::FunctionCall {
            receiver,
            prefix_k,
            args,
            ..
        } => {
            prefix_k
                .as_deref()
                .into_iter()
                .chain(receiver.as_deref())
                .chain(args)
                .for_each(go);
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
        | TypedExprKind::StmtExpr { expr: e, .. } => go(e),
        TypedExprKind::Binary {
            left: a, right: b, ..
        }
        | TypedExprKind::SeqComprehension { len: a, init: b } => {
            go(a);
            go(b);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            go(first);
            for (_, r) in ops {
                go(r);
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
            [a, b, c].into_iter().map(AsRef::as_ref).for_each(go);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => xs.iter().for_each(go),
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                go(k);
                go(v);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            range
                .as_deref()
                .into_iter()
                .chain(term.as_deref())
                .chain(map_val.as_deref())
                .for_each(go);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            go(receiver);
            for (_, v) in updates {
                go(v);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            go(callee);
            args.iter().for_each(go);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            std::iter::once(receiver.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
                .for_each(go);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter()
                .chain(std::iter::once(body.as_ref()))
                .for_each(go);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            go(scrutinee);
            for c in cases {
                go(&c.body);
            }
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            range
                .as_deref()
                .into_iter()
                .chain(std::iter::once(body.as_ref()))
                .for_each(go);
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            requires
                .iter()
                .chain(reads)
                .chain(std::iter::once(body.as_ref()))
                .for_each(go);
        }
        _ => {}
    }
}

fn collect_rec_call_locals_pattern(
    pat: &TypedPattern,
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    match pat {
        TypedPattern::Wildcard(..) => false,
        TypedPattern::Var(v) => v.default.as_ref().is_some_and(|def| {
            collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals)
        }),
        TypedPattern::Lit(e) => collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            let mut found = false;
            for a in args {
                found |=
                    collect_rec_call_locals_pattern(a, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedPattern::Or { left, right, .. } => {
            let l = collect_rec_call_locals_pattern(left, rec_fns, rec_fn_dec_indices, out_locals);
            let r = collect_rec_call_locals_pattern(right, rec_fns, rec_fn_dec_indices, out_locals);
            l || r
        }
    }
}

fn collect_rec_call_locals_assign_lhs(
    lhs: &TypedAssignLhs,
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    match lhs {
        TypedAssignLhs::Local(..) => false,
        TypedAssignLhs::Field { receiver, .. } => {
            collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let mut found =
                collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            for i in indices {
                found |= collect_rec_call_locals(i, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
    }
}

fn collect_rec_call_locals_stmts(
    stmts: &[TypedStmt],
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    let mut found = false;
    for s in stmts {
        found |= collect_rec_call_locals_stmt(s, rec_fns, rec_fn_dec_indices, out_locals);
    }
    found
}

#[allow(clippy::too_many_lines)]
fn collect_rec_call_locals_stmt(
    stmt: &TypedStmt,
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => {
            collect_rec_call_locals_stmts(xs, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedStmtKind::VarDecl { vars, init } => {
            let mut found = false;
            for v in vars {
                if let Some(def) = &v.default {
                    found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            found |=
                                collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => {
                    found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
                }
                None => {}
            }
            found
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let mut found = false;
            for l in lhs {
                found |=
                    collect_rec_call_locals_assign_lhs(l, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            found
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let mut found = false;
            for l in lhs {
                found |=
                    collect_rec_call_locals_assign_lhs(l, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals(predicate, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            let mut found = false;
            if let Some(k) = prefix_k {
                found |= collect_rec_call_locals(k, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(r) = receiver {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for a in args {
                found |= collect_rec_call_locals(a, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for o in outs {
                found |=
                    collect_rec_call_locals_assign_lhs(o, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let mut found = false;
            if let Some(c) = cond {
                found |= collect_rec_call_locals(c, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found |=
                collect_rec_call_locals_stmts(then_branch, rec_fns, rec_fn_dec_indices, out_locals);
            if let Some(el) = else_branch {
                found |= collect_rec_call_locals_stmt(el, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::IfCase { cases } => {
            let mut found = false;
            for (g, b, _) in cases {
                found |= collect_rec_call_locals(g, rec_fns, rec_fn_dec_indices, out_locals);
                found |= collect_rec_call_locals_stmts(b, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            let mut found = false;
            if let Some(c) = cond {
                found |= collect_rec_call_locals(c, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for i in invariants {
                found |= collect_rec_call_locals(&i.expr, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            for m in modifies {
                found |= collect_rec_call_locals(m, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(b) = body {
                found |= collect_rec_call_locals_stmts(b, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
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
            let mut found = false;
            if let Some(def) = &var.default {
                found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found |= collect_rec_call_locals(start, rec_fns, rec_fn_dec_indices, out_locals);
            if let Some(e) = end {
                found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for i in invariants {
                found |= collect_rec_call_locals(&i.expr, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            for m in modifies {
                found |= collect_rec_call_locals(m, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(b) = body {
                found |= collect_rec_call_locals_stmts(b, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let mut found =
                collect_rec_call_locals(scrutinee, rec_fns, rec_fn_dec_indices, out_locals);
            for c in cases {
                found |= collect_rec_call_locals_pattern(
                    &c.pattern,
                    rec_fns,
                    rec_fn_dec_indices,
                    out_locals,
                );
                found |=
                    collect_rec_call_locals_stmts(&c.body, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            let mut found = collect_rec_call_locals(expr, rec_fns, rec_fn_dec_indices, out_locals);
            if let Some(blk) = by_block {
                found |=
                    collect_rec_call_locals_stmts(blk, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::Expect { expr, msg } => {
            let mut found = collect_rec_call_locals(expr, rec_fns, rec_fn_dec_indices, out_locals);
            if let Some(m) = msg {
                found |= collect_rec_call_locals(m, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            let mut found = false;
            if let Some(dk) = default_op_k {
                found |= collect_rec_call_locals(dk, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for l in lines {
                found |= collect_rec_call_locals(&l.expr, rec_fns, rec_fn_dec_indices, out_locals);
                if let Some(lk) = &l.op_k {
                    found |= collect_rec_call_locals(lk, rec_fns, rec_fn_dec_indices, out_locals);
                }
                for h in &l.hints {
                    found |=
                        collect_rec_call_locals_stmts(h, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            found
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            let mut found = false;
            for b in binders {
                if let Some(def) = &b.default {
                    found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            if let Some(r) = range {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for e in ensures {
                found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(b) = body {
                found |= collect_rec_call_locals_stmts(b, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            let mut found = false;
            for v in values {
                found |= collect_rec_call_locals(v, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_rec_call_locals_stmt(inner, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedStmtKind::Opaque { ensures, body } => {
            let mut found = false;
            for e in ensures {
                found |= collect_rec_call_locals(&e.expr, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals_stmts(body, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => false,
    }
}

#[allow(clippy::too_many_lines)]
fn collect_rec_call_locals(
    expr: &TypedExpr,
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            prefix_k,
            ..
        } => {
            let mut found = rec_fns.contains(func);
            if found {
                if let Some(indices) = rec_fn_dec_indices.get(func) {
                    for &idx in indices {
                        if let Some(arg) = args.get(idx) {
                            collect_all_locals(arg, out_locals);
                        }
                    }
                } else {
                    if let Some(r) = receiver {
                        collect_all_locals(r, out_locals);
                    }
                    for a in args {
                        collect_all_locals(a, out_locals);
                    }
                }
            }
            if let Some(k) = prefix_k {
                found |= collect_rec_call_locals(k, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(r) = receiver {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for a in args {
                found |= collect_rec_call_locals(a, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            let l = collect_rec_call_locals(left, rec_fns, rec_fn_dec_indices, out_locals);
            let r = collect_rec_call_locals(right, rec_fns, rec_fn_dec_indices, out_locals);
            l || r
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            let kv = collect_rec_call_locals(k, rec_fns, rec_fn_dec_indices, out_locals);
            let l = collect_rec_call_locals(left, rec_fns, rec_fn_dec_indices, out_locals);
            let r = collect_rec_call_locals(right, rec_fns, rec_fn_dec_indices, out_locals);
            kv || l || r
        }
        TypedExprKind::ChainedRel { first, ops } => {
            let mut found = collect_rec_call_locals(first, rec_fns, rec_fn_dec_indices, out_locals);
            for (_, r) in ops {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. } => {
            let mut found = false;
            for x in xs {
                found |= collect_rec_call_locals(x, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            let mut found = false;
            for (k, v) in entries {
                found |= collect_rec_call_locals(k, rec_fns, rec_fn_dec_indices, out_locals);
                found |= collect_rec_call_locals(v, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            let mut found = false;
            for b in binders {
                if let Some(def) = &b.default {
                    found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            if let Some(r) = range {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(t) = term {
                found |= collect_rec_call_locals(t, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(v) = map_val {
                found |= collect_rec_call_locals(v, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for tg in triggers {
                for t in tg {
                    found |= collect_rec_call_locals(t, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            found
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            let mut found =
                collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            for (_, v) in updates {
                found |= collect_rec_call_locals(v, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            let mut found =
                collect_rec_call_locals(callee, rec_fns, rec_fn_dec_indices, out_locals);
            for a in args {
                found |= collect_rec_call_locals(a, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let a = collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            let b = collect_rec_call_locals(index, rec_fns, rec_fn_dec_indices, out_locals);
            let c = collect_rec_call_locals(value, rec_fns, rec_fn_dec_indices, out_locals);
            a || b || c
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let mut found =
                collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            if let Some(s) = start {
                found |= collect_rec_call_locals(s, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(e) = end {
                found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let a = collect_rec_call_locals(cond, rec_fns, rec_fn_dec_indices, out_locals);
            let b = collect_rec_call_locals(then_branch, rec_fns, rec_fn_dec_indices, out_locals);
            let c = collect_rec_call_locals(else_branch, rec_fns, rec_fn_dec_indices, out_locals);
            a || b || c
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            let mut found = false;
            for v in vars {
                if let Some(def) = &v.default {
                    found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            for r in rhs {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals(body, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let mut found =
                collect_rec_call_locals(scrutinee, rec_fns, rec_fn_dec_indices, out_locals);
            for c in cases {
                found |= collect_rec_call_locals_pattern(
                    &c.pattern,
                    rec_fns,
                    rec_fn_dec_indices,
                    out_locals,
                );
                found |= collect_rec_call_locals(&c.body, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            let mut found = false;
            for b in binders {
                if let Some(def) = &b.default {
                    found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            if let Some(r) = range {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found |= collect_rec_call_locals(body, rec_fns, rec_fn_dec_indices, out_locals);
            for tg in triggers {
                for t in tg {
                    found |= collect_rec_call_locals(t, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            found
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let mut found = false;
            for p in params {
                if let Some(def) = &p.default {
                    found |= collect_rec_call_locals(def, rec_fns, rec_fn_dec_indices, out_locals);
                }
            }
            for r in requires {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for r in reads {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals(body, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let s = collect_rec_call_locals_stmt(stmt, rec_fns, rec_fn_dec_indices, out_locals);
            let e = collect_rec_call_locals(inner, rec_fns, rec_fn_dec_indices, out_locals);
            s || e
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            let mut found = false;
            if let Some(r) = receiver {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for i in indices {
                found |= collect_rec_call_locals(i, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            let mut found = false;
            for d in dims {
                found |= collect_rec_call_locals(d, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(i) = init {
                found |= collect_rec_call_locals(i, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => {
            collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => false,
    }
}

fn collect_all_locals_pattern(pat: &TypedPattern, out: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => {
            if let Some(def) = &v.default {
                collect_all_locals(def, out);
            }
        }
        TypedPattern::Lit(e) => collect_all_locals(e, out),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_all_locals_pattern(a, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_all_locals_pattern(left, out);
            collect_all_locals_pattern(right, out);
        }
    }
}

fn collect_all_locals_assign_lhs(lhs: &TypedAssignLhs, out: &mut HashSet<LocalId>) {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => {
            out.insert(*id);
        }
        TypedAssignLhs::Field { receiver, .. } => collect_all_locals(receiver, out),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            collect_all_locals(receiver, out);
            for i in indices {
                collect_all_locals(i, out);
            }
        }
    }
}

fn collect_all_locals_stmts(stmts: &[TypedStmt], out: &mut HashSet<LocalId>) {
    for s in stmts {
        collect_all_locals_stmt(s, out);
    }
}

#[allow(clippy::too_many_lines)]
fn collect_all_locals_stmt(stmt: &TypedStmt, out: &mut HashSet<LocalId>) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => collect_all_locals_stmts(xs, out),
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                if let Some(def) = &v.default {
                    collect_all_locals(def, out);
                }
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            collect_all_locals(e, out);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => collect_all_locals(e, out),
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                collect_all_locals_assign_lhs(l, out);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_all_locals(e, out);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                collect_all_locals_assign_lhs(l, out);
            }
            collect_all_locals(predicate, out);
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_all_locals(k, out);
            }
            if let Some(r) = receiver {
                collect_all_locals(r, out);
            }
            for a in args {
                collect_all_locals(a, out);
            }
            for o in outs {
                collect_all_locals_assign_lhs(o, out);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            collect_all_locals(e, out);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_all_locals(c, out);
            }
            collect_all_locals_stmts(then_branch, out);
            if let Some(el) = else_branch {
                collect_all_locals_stmt(el, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_all_locals(g, out);
                collect_all_locals_stmts(b, out);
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
                collect_all_locals(c, out);
            }
            for i in invariants {
                collect_all_locals(&i.expr, out);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    collect_all_locals(e, out);
                }
            }
            for m in modifies {
                collect_all_locals(m, out);
            }
            if let Some(b) = body {
                collect_all_locals_stmts(b, out);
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
                collect_all_locals(def, out);
            }
            collect_all_locals(start, out);
            if let Some(e) = end {
                collect_all_locals(e, out);
            }
            for i in invariants {
                collect_all_locals(&i.expr, out);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    collect_all_locals(e, out);
                }
            }
            for m in modifies {
                collect_all_locals(m, out);
            }
            if let Some(b) = body {
                collect_all_locals_stmts(b, out);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_all_locals(scrutinee, out);
            for c in cases {
                collect_all_locals_pattern(&c.pattern, out);
                collect_all_locals_stmts(&c.body, out);
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_all_locals(expr, out);
            if let Some(blk) = by_block {
                collect_all_locals_stmts(blk, out);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            collect_all_locals(expr, out);
            if let Some(m) = msg {
                collect_all_locals(m, out);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                collect_all_locals(dk, out);
            }
            for l in lines {
                collect_all_locals(&l.expr, out);
                if let Some(lk) = &l.op_k {
                    collect_all_locals(lk, out);
                }
                for h in &l.hints {
                    collect_all_locals_stmts(h, out);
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
                    collect_all_locals(def, out);
                }
            }
            if let Some(r) = range {
                collect_all_locals(r, out);
            }
            for e in ensures {
                collect_all_locals(e, out);
            }
            if let Some(b) = body {
                collect_all_locals_stmts(b, out);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            for v in values {
                collect_all_locals(v, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_all_locals_stmt(inner, out),
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                collect_all_locals(&e.expr, out);
            }
            collect_all_locals_stmts(body, out);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_all_locals(expr: &TypedExpr, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            out.insert(*id);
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => collect_all_locals(e, out),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            collect_all_locals(left, out);
            collect_all_locals(right, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_all_locals(k, out);
            collect_all_locals(left, out);
            collect_all_locals(right, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_all_locals(first, out);
            for (_, r) in ops {
                collect_all_locals(r, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_all_locals(receiver, out);
            for i in indices {
                collect_all_locals(i, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_all_locals(receiver, out);
            collect_all_locals(index, out);
            collect_all_locals(value, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_all_locals(receiver, out);
            if let Some(s) = start {
                collect_all_locals(s, out);
            }
            if let Some(e) = end {
                collect_all_locals(e, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_all_locals(k, out);
            }
            if let Some(r) = receiver {
                collect_all_locals(r, out);
            }
            for a in args {
                collect_all_locals(a, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_all_locals(callee, out);
            for a in args {
                collect_all_locals(a, out);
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
                collect_all_locals(a, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_all_locals(k, out);
                collect_all_locals(v, out);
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
                    collect_all_locals(def, out);
                }
            }
            let mut inner = HashSet::new();
            if let Some(r) = range {
                collect_all_locals(r, &mut inner);
            }
            if let Some(t) = term {
                collect_all_locals(t, &mut inner);
            }
            if let Some(v) = map_val {
                collect_all_locals(v, &mut inner);
            }
            for tg in triggers {
                for t in tg {
                    collect_all_locals(t, &mut inner);
                }
            }
            for b in binders {
                inner.remove(&b.id);
            }
            out.extend(inner);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_all_locals(receiver, out);
            for (_, v) in updates {
                collect_all_locals(v, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_all_locals(cond, out);
            collect_all_locals(then_branch, out);
            collect_all_locals(else_branch, out);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                if let Some(def) = &v.default {
                    collect_all_locals(def, out);
                }
            }
            for r in rhs {
                collect_all_locals(r, out);
            }
            let mut inner = HashSet::new();
            collect_all_locals(body, &mut inner);
            for v in vars {
                inner.remove(&v.id);
            }
            out.extend(inner);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_all_locals(scrutinee, out);
            for c in cases {
                collect_all_locals_pattern(&c.pattern, out);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut inner = HashSet::new();
                collect_all_locals(&c.body, &mut inner);
                for id in pat_ids {
                    inner.remove(&id);
                }
                out.extend(inner);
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
                    collect_all_locals(def, out);
                }
            }
            let mut inner = HashSet::new();
            if let Some(r) = range {
                collect_all_locals(r, &mut inner);
            }
            collect_all_locals(body, &mut inner);
            for tg in triggers {
                for t in tg {
                    collect_all_locals(t, &mut inner);
                }
            }
            for b in binders {
                inner.remove(&b.id);
            }
            out.extend(inner);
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
                    collect_all_locals(def, out);
                }
            }
            let mut inner = HashSet::new();
            for r in requires {
                collect_all_locals(r, &mut inner);
            }
            for r in reads {
                collect_all_locals(r, &mut inner);
            }
            collect_all_locals(body, &mut inner);
            for p in params {
                inner.remove(&p.id);
            }
            out.extend(inner);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            collect_all_locals_stmt(stmt, out);
            collect_all_locals(inner, out);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_all_locals(r, out);
            }
            for i in indices {
                collect_all_locals(i, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_all_locals(d, out);
            }
            if let Some(i) = init {
                collect_all_locals(i, out);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => collect_all_locals(r, out),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

enum InductionMetric {
    Standard,
    NegatedInt,
    UpperMinusInt(TypedExpr),
    Expr(TypedExpr),
}

fn select_induction_param_and_lt(
    m: &MethodHir,
    prefix_k_locals: &HashSet<LocalId>,
    rec_arg_locals: &HashSet<LocalId>,
) -> Option<(usize, InductionMetric)> {
    if m.has_explicit_decreases {
        let TypedDecreases::Expr(de) = m.decreases.first()? else {
            return None;
        };
        match &de.kind {
            TypedExprKind::Local(pid, _) => {
                let idx = m
                    .params
                    .iter()
                    .position(|p| p.id == *pid && is_inductive_ty(&p.ty))?;
                return Some((idx, InductionMetric::Standard));
            }
            TypedExprKind::Unary {
                op: bayleaf_syntax::UnOp::Neg,
                expr,
            } if m.decreases.len() == 1 => {
                if let TypedExprKind::Local(pid, _) = &expr.kind {
                    let idx = m.params.iter().position(|p| {
                        p.id == *pid && matches!(p.ty.unwrap_subset_base(), Ty::Int | Ty::Nat)
                    })?;
                    return Some((idx, InductionMetric::NegatedInt));
                }
                return None;
            }
            TypedExprKind::Binary {
                op: BinOp::Sub,
                left,
                right,
            } if m.decreases.len() == 1 => {
                if let TypedExprKind::Local(pid, _) = &right.kind
                    && !mentions_local(left, *pid)
                {
                    let idx = m.params.iter().position(|p| {
                        p.id == *pid && matches!(p.ty.unwrap_subset_base(), Ty::Int | Ty::Nat)
                    })?;
                    return Some((idx, InductionMetric::UpperMinusInt((**left).clone())));
                }
                return None;
            }
            _ if is_inductive_ty(&de.ty) => {
                let mut de_locals = HashSet::new();
                collect_all_locals(de, &mut de_locals);
                let mut matched = m
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| de_locals.contains(&p.id))
                    .map(|(i, _)| i);
                if let Some(idx) = matched.next()
                    && matched.next().is_none()
                {
                    return Some((idx, InductionMetric::Expr(de.clone())));
                }
                return None;
            }
            _ => return None,
        }
    }
    let idx = m
        .induction_vars
        .iter()
        .find_map(|id| {
            m.params
                .iter()
                .position(|p| p.id == *id && is_inductive_ty(&p.ty))
        })
        .or_else(|| {
            m.params
                .iter()
                .position(|p| is_inductive_ty(&p.ty) && prefix_k_locals.contains(&p.id))
        })
        .or_else(|| {
            m.params
                .iter()
                .position(|p| is_inductive_ty(&p.ty) && rec_arg_locals.contains(&p.id))
        })
        .or_else(|| m.params.iter().position(|p| is_inductive_ty(&p.ty)))?;
    Some((idx, InductionMetric::Standard))
}

fn build_neg_decreases_lt(smaller: &TypedExpr, larger: &TypedExpr) -> TypedExpr {
    let sp = larger.span;
    let zero = TypedExpr {
        kind: TypedExprKind::IntLit("0".to_owned()),
        ty: Ty::Int,
        span: sp,
    };
    let le0 = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Le,
            left: Box::new(smaller.clone()),
            right: Box::new(zero),
        },
        ty: Ty::Bool,
        span: sp,
    };
    let gt = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Lt,
            left: Box::new(larger.clone()),
            right: Box::new(smaller.clone()),
        },
        ty: Ty::Bool,
        span: sp,
    };
    and_expr(le0, gt)
}

fn build_upper_sub_decreases_lt(
    upper: &TypedExpr,
    smaller: &TypedExpr,
    larger: &TypedExpr,
) -> TypedExpr {
    let sp = larger.span;
    let le_up = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Le,
            left: Box::new(smaller.clone()),
            right: Box::new(upper.clone()),
        },
        ty: Ty::Bool,
        span: sp,
    };
    let gt = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Lt,
            left: Box::new(larger.clone()),
            right: Box::new(smaller.clone()),
        },
        ty: Ty::Bool,
        span: sp,
    };
    and_expr(le_up, gt)
}

fn expr_uses_prefix_or_codatatype(expr: &TypedExpr, codatatypes: &HashSet<DefId>) -> bool {
    if matches!(
        expr.ty.unwrap_subset_base(),
        Ty::Datatype { id, .. } if codatatypes.contains(id)
    ) {
        return true;
    }
    match &expr.kind {
        TypedExprKind::PrefixEq { .. } => true,
        TypedExprKind::FunctionCall {
            prefix_k,
            receiver,
            args,
            ..
        } => {
            prefix_k.is_some()
                || receiver
                    .as_deref()
                    .is_some_and(|r| expr_uses_prefix_or_codatatype(r, codatatypes))
                || args
                    .iter()
                    .any(|a| expr_uses_prefix_or_codatatype(a, codatatypes))
        }
        TypedExprKind::Binary { left, right, .. } => {
            expr_uses_prefix_or_codatatype(left, codatatypes)
                || expr_uses_prefix_or_codatatype(right, codatatypes)
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. } => {
            expr_uses_prefix_or_codatatype(e, codatatypes)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_prefix_or_codatatype(cond, codatatypes)
                || expr_uses_prefix_or_codatatype(then_branch, codatatypes)
                || expr_uses_prefix_or_codatatype(else_branch, codatatypes)
        }
        _ => false,
    }
}

fn build_lex_decreases_lt(
    m: &MethodHir,
    indices: &[usize],
    sub_map: &HashMap<LocalId, TypedExpr>,
) -> Option<TypedExpr> {
    let sp = m.span;
    let mut disj: Option<TypedExpr> = None;
    for (k, &idx_k) in indices.iter().enumerate() {
        let pk = &m.params[idx_k];
        let orig_k = TypedExpr {
            kind: TypedExprKind::Local(pk.id, pk.name.clone()),
            ty: pk.ty.clone(),
            span: sp,
        };
        let mut term = build_decreases_lt(&sub_map[&pk.id], &orig_k, &pk.ty)?;
        for &idx_j in &indices[..k] {
            let pj = &m.params[idx_j];
            let orig_j = TypedExpr {
                kind: TypedExprKind::Local(pj.id, pj.name.clone()),
                ty: pj.ty.clone(),
                span: sp,
            };
            let eq_j = TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(sub_map[&pj.id].clone()),
                    right: Box::new(orig_j),
                },
                ty: Ty::Bool,
                span: sp,
            };
            term = and_expr(eq_j, term);
        }
        disj = Some(match disj {
            None => term,
            Some(prev) => or_expr(prev, term),
        });
    }
    disj
}

fn build_metric_decreases_lt(
    metric: &InductionMetric,
    prime_ref: &TypedExpr,
    orig_ref: &TypedExpr,
    param: &VarDeclHir,
    sub_map: &HashMap<LocalId, TypedExpr>,
) -> Option<TypedExpr> {
    match metric {
        InductionMetric::Standard => build_decreases_lt(prime_ref, orig_ref, &param.ty),
        InductionMetric::NegatedInt => Some(build_neg_decreases_lt(prime_ref, orig_ref)),
        InductionMetric::UpperMinusInt(upper) => {
            Some(build_upper_sub_decreases_lt(upper, prime_ref, orig_ref))
        }
        InductionMetric::Expr(de) => {
            let prime_de = subst_locals_with_this(de, sub_map, None);
            build_decreases_lt(&prime_de, de, &de.ty)
        }
    }
}

fn build_multi_param_induction_assumption(
    m: &MethodHir,
    param: &VarDeclHir,
    metric: &InductionMetric,
    lex_indices: &[usize],
    next_id: &mut u32,
) -> Option<TypedStmt> {
    let sp = m.span;
    let mut binders = Vec::with_capacity(m.params.len());
    let mut sub_map = HashMap::new();
    for p in &m.params {
        if matches!(p.ty.unwrap_subset_base(), Ty::Arrow { .. })
            && p.id != param.id
            && !lex_indices.iter().any(|&i| m.params[i].id == p.id)
        {
            continue;
        }
        let pid = LocalId(*next_id);
        *next_id = next_id.saturating_add(1);
        let pvar = VarDeclHir {
            id: pid,
            name: format!("_ind_{}", p.name),
            ty: p.ty.clone(),
            is_ghost: true,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: sp,
        };
        sub_map.insert(
            p.id,
            TypedExpr {
                kind: TypedExprKind::Local(pid, pvar.name.clone()),
                ty: p.ty.clone(),
                span: sp,
            },
        );
        binders.push(pvar);
    }
    let orig_ref = TypedExpr {
        kind: TypedExprKind::Local(param.id, param.name.clone()),
        ty: param.ty.clone(),
        span: sp,
    };
    let prime_ref = sub_map[&param.id].clone();
    let dec_lt = if (2..=3).contains(&lex_indices.len()) {
        build_lex_decreases_lt(m, lex_indices, &sub_map)
    } else {
        None
    }
    .or_else(|| build_metric_decreases_lt(metric, &prime_ref, &orig_ref, param, &sub_map))?;
    let mut conj = dec_lt;
    for req in &m.requires {
        let inst_req = subst_locals_with_this(&req.expr, &sub_map, None);
        conj = and_expr(conj, inst_req);
    }
    let mut ens_conj = None;
    for ens in &m.ensures {
        let inst_ens = subst_locals_with_this(&ens.expr, &sub_map, None);
        ens_conj = Some(match ens_conj {
            None => inst_ens,
            Some(prev) => and_expr(prev, inst_ens),
        });
    }
    let goal = ens_conj?;
    let body = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Implies,
            left: Box::new(conj),
            right: Box::new(goal),
        },
        ty: Ty::Bool,
        span: sp,
    };
    let quant = TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Forall,
            binders,
            range: None,
            body: Box::new(body),
            triggers: Vec::new(),
            has_induction: false,
            induction_disabled: false,
            no_split: false,
            allow_matching_loop: false,
            no_matching_loop_rewrite: false,
        },
        ty: Ty::Bool,
        span: sp,
    };
    Some(TypedStmt {
        kind: TypedStmtKind::Assume {
            expr: quant,
            assume_wf: false,
        },
        span: sp,
    })
}

fn should_use_multi_param_induction(
    m: &MethodHir,
    codatatypes: &HashSet<DefId>,
    rec_arg_locals: &HashSet<LocalId>,
    force_all: bool,
) -> bool {
    m.induction_vars.is_empty()
        && m.params.len() > 1
        && (m
            .requires
            .iter()
            .any(|r| expr_uses_prefix_or_codatatype(&r.expr, codatatypes))
            || m.ensures
                .iter()
                .any(|e| expr_uses_prefix_or_codatatype(&e.expr, codatatypes))
            || m.params.iter().any(|p| {
                matches!(
                    p.ty.unwrap_subset_base(),
                    Ty::Datatype { id, .. } if codatatypes.contains(id)
                )
            })
            || (m.params.len() <= 6
                && ((force_all
                    && m.params.iter().any(|p| {
                        is_inductive_ty(&p.ty)
                            && !matches!(p.ty.unwrap_subset_base(), Ty::Arrow { .. })
                    }))
                    || m.params
                        .iter()
                        .filter(|p| {
                            rec_arg_locals.contains(&p.id)
                                && !matches!(p.ty.unwrap_subset_base(), Ty::Arrow { .. })
                        })
                        .count()
                        > 1)))
}

fn collect_prefix_k_locals(expr: &TypedExpr, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            if let TypedExprKind::Local(pid, _) = &k.kind {
                out.insert(*pid);
            }
            collect_prefix_k_locals(k, out);
            collect_prefix_k_locals(left, out);
            collect_prefix_k_locals(right, out);
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                if let TypedExprKind::Local(pid, _) = &k.kind {
                    out.insert(*pid);
                }
                collect_prefix_k_locals(k, out);
            }
            if let Some(r) = receiver {
                collect_prefix_k_locals(r, out);
            }
            for a in args {
                collect_prefix_k_locals(a, out);
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::Old { expr: e, .. } => collect_prefix_k_locals(e, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_prefix_k_locals(left, out);
            collect_prefix_k_locals(right, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_prefix_k_locals(cond, out);
            collect_prefix_k_locals(then_branch, out);
            collect_prefix_k_locals(else_branch, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                collect_prefix_k_locals(r, out);
            }
            collect_prefix_k_locals(body, out);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_prefix_k_locals(r, out);
            }
            collect_prefix_k_locals(body, out);
        }
        _ => {}
    }
}

fn lex_induction_indices(
    m: &MethodHir,
    prefix_k_locals: &HashSet<LocalId>,
    rec_arg_locals: &HashSet<LocalId>,
) -> Vec<usize> {
    if m.has_explicit_decreases || !m.induction_vars.is_empty() {
        return Vec::new();
    }
    let mut indices = Vec::new();
    for (i, p) in m.params.iter().enumerate() {
        if is_inductive_ty(&p.ty) && prefix_k_locals.contains(&p.id) {
            indices.push(i);
        }
    }
    for (i, p) in m.params.iter().enumerate() {
        if is_inductive_ty(&p.ty) && rec_arg_locals.contains(&p.id) && !indices.contains(&i) {
            indices.push(i);
        }
    }
    if !prefix_k_locals.is_empty() && indices.len() > 3 {
        indices.truncate(3);
    }
    indices
}

fn collect_single_ind_triggers(
    prime_id: LocalId,
    prime_ref: &TypedExpr,
    conj: &TypedExpr,
    goal: &TypedExpr,
    rec_fns: &HashSet<DefId>,
) -> Vec<Vec<TypedExpr>> {
    let mut triggers = Vec::new();
    let mut seen_triggers = HashSet::new();
    if matches!(prime_ref.ty.unwrap_subset_base(), Ty::Seq(_)) {
        let seq_len = TypedExpr {
            kind: TypedExprKind::Cardinality(Box::new(prime_ref.clone())),
            ty: Ty::Nat,
            span: prime_ref.span,
        };
        seen_triggers.insert(canonical_expr_key(&seq_len));
        triggers.push(vec![seq_len]);
    }
    let mut inner_bound = HashSet::new();
    collect_rec_call_triggers(
        conj,
        rec_fns,
        prime_id,
        &mut inner_bound,
        &mut seen_triggers,
        &mut triggers,
    );
    collect_rec_call_triggers(
        goal,
        rec_fns,
        prime_id,
        &mut inner_bound,
        &mut seen_triggers,
        &mut triggers,
    );
    triggers
}

fn build_induction_assumption(
    m: &MethodHir,
    rec_fns: &HashSet<DefId>,
    codatatypes: &HashSet<DefId>,
    prefix_k_locals: &HashSet<LocalId>,
    rec_arg_locals: &HashSet<LocalId>,
    force_all: bool,
    next_id: &mut u32,
) -> Option<TypedStmt> {
    let sp = m.span;
    let (idx, metric) = select_induction_param_and_lt(m, prefix_k_locals, rec_arg_locals)?;
    let param = &m.params[idx];
    if should_use_multi_param_induction(m, codatatypes, rec_arg_locals, force_all) {
        let lex_indices = lex_induction_indices(m, prefix_k_locals, rec_arg_locals);
        return build_multi_param_induction_assumption(m, param, &metric, &lex_indices, next_id);
    }

    let prime_id = LocalId(*next_id);
    *next_id = next_id.saturating_add(1);
    let prime_var = VarDeclHir {
        id: prime_id,
        name: format!("$ind_{}", param.name),
        ty: param.ty.clone(),
        is_ghost: true,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span: sp,
    };
    let orig_ref = TypedExpr {
        kind: TypedExprKind::Local(param.id, param.name.clone()),
        ty: param.ty.clone(),
        span: sp,
    };
    let prime_ref = TypedExpr {
        kind: TypedExprKind::Local(prime_id, prime_var.name.clone()),
        ty: param.ty.clone(),
        span: sp,
    };

    let sub_map = HashMap::from([(param.id, prime_ref.clone())]);
    let dec_lt = build_metric_decreases_lt(&metric, &prime_ref, &orig_ref, param, &sub_map)?;

    let mut conj = dec_lt;
    for req in &m.requires {
        let inst_req = subst_local(&req.expr, param.id, &prime_ref);
        conj = and_expr(conj, inst_req);
    }

    let mut ens_conj = None;
    for ens in &m.ensures {
        let inst_ens = subst_local(&ens.expr, param.id, &prime_ref);
        ens_conj = Some(match ens_conj {
            None => inst_ens,
            Some(prev) => and_expr(prev, inst_ens),
        });
    }
    let goal = ens_conj?;
    let triggers = collect_single_ind_triggers(prime_id, &prime_ref, &conj, &goal, rec_fns);

    let body = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Implies,
            left: Box::new(conj),
            right: Box::new(goal),
        },
        ty: Ty::Bool,
        span: sp,
    };

    let quant = TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Forall,
            binders: vec![prime_var],
            range: None,
            body: Box::new(body),
            triggers,
            has_induction: false,
            induction_disabled: false,
            no_split: false,
            allow_matching_loop: false,
            no_matching_loop_rewrite: false,
        },
        ty: Ty::Bool,
        span: sp,
    };

    Some(TypedStmt {
        kind: TypedStmtKind::Assume {
            expr: quant,
            assume_wf: false,
        },
        span: sp,
    })
}

#[allow(clippy::too_many_lines)]
fn collect_rec_call_triggers(
    expr: &TypedExpr,
    rec_fns: &HashSet<DefId>,
    target: LocalId,
    inner_bound: &mut HashSet<LocalId>,
    seen: &mut HashSet<String>,
    out: &mut Vec<Vec<TypedExpr>>,
) {
    if out.len() >= 6 {
        return;
    }
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if rec_fns.contains(func) && mentions_valid_target(expr, target, inner_bound) {
                let k = canonical_expr_key(expr);
                if seen.insert(k) {
                    out.push(vec![expr.clone()]);
                }
            }
            if let Some(k) = prefix_k {
                collect_rec_call_triggers(k, rec_fns, target, inner_bound, seen, out);
            }
            if let Some(r) = receiver {
                collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
            }
            for a in args {
                collect_rec_call_triggers(a, rec_fns, target, inner_bound, seen, out);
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            collect_rec_call_triggers(e, rec_fns, target, inner_bound, seen, out);
        }
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            collect_rec_call_triggers(left, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(right, rec_fns, target, inner_bound, seen, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_rec_call_triggers(k, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(left, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(right, rec_fns, target, inner_bound, seen, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_rec_call_triggers(first, rec_fns, target, inner_bound, seen, out);
            for (_, r) in ops {
                collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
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
                collect_rec_call_triggers(x, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_rec_call_triggers(k, rec_fns, target, inner_bound, seen, out);
                collect_rec_call_triggers(v, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_rec_call_triggers(receiver, rec_fns, target, inner_bound, seen, out);
            for (_, v) in updates {
                collect_rec_call_triggers(v, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            collect_rec_call_triggers(callee, rec_fns, target, inner_bound, seen, out);
            for a in args {
                collect_rec_call_triggers(a, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_rec_call_triggers(receiver, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(index, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(value, rec_fns, target, inner_bound, seen, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_rec_call_triggers(receiver, rec_fns, target, inner_bound, seen, out);
            if let Some(s) = start {
                collect_rec_call_triggers(s, rec_fns, target, inner_bound, seen, out);
            }
            if let Some(e) = end {
                collect_rec_call_triggers(e, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_rec_call_triggers(cond, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(then_branch, rec_fns, target, inner_bound, seen, out);
            collect_rec_call_triggers(else_branch, rec_fns, target, inner_bound, seen, out);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
            }
            if vars.iter().all(|v| v.id != target) {
                let mut added = Vec::new();
                for v in vars {
                    if inner_bound.insert(v.id) {
                        added.push(v.id);
                    }
                }
                collect_rec_call_triggers(body, rec_fns, target, inner_bound, seen, out);
                for id in added {
                    inner_bound.remove(&id);
                }
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_rec_call_triggers(scrutinee, rec_fns, target, inner_bound, seen, out);
            for c in cases {
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                if !pat_ids.contains(&target) {
                    let mut added = Vec::new();
                    for id in pat_ids {
                        if inner_bound.insert(id) {
                            added.push(id);
                        }
                    }
                    collect_rec_call_triggers(&c.body, rec_fns, target, inner_bound, seen, out);
                    for id in added {
                        inner_bound.remove(&id);
                    }
                }
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            if binders.iter().all(|b| b.id != target) {
                let mut added = Vec::new();
                for b in binders {
                    if inner_bound.insert(b.id) {
                        added.push(b.id);
                    }
                }
                if let Some(r) = range {
                    collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
                }
                collect_rec_call_triggers(body, rec_fns, target, inner_bound, seen, out);
                for tg in triggers {
                    for t in tg {
                        collect_rec_call_triggers(t, rec_fns, target, inner_bound, seen, out);
                    }
                }
                for id in added {
                    inner_bound.remove(&id);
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
            if binders.iter().all(|b| b.id != target) {
                let mut added = Vec::new();
                for b in binders {
                    if inner_bound.insert(b.id) {
                        added.push(b.id);
                    }
                }
                if let Some(r) = range {
                    collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
                }
                if let Some(t) = term {
                    collect_rec_call_triggers(t, rec_fns, target, inner_bound, seen, out);
                }
                if let Some(v) = map_val {
                    collect_rec_call_triggers(v, rec_fns, target, inner_bound, seen, out);
                }
                for tg in triggers {
                    for t in tg {
                        collect_rec_call_triggers(t, rec_fns, target, inner_bound, seen, out);
                    }
                }
                for id in added {
                    inner_bound.remove(&id);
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
            if params.iter().all(|p| p.id != target) {
                let mut added = Vec::new();
                for p in params {
                    if inner_bound.insert(p.id) {
                        added.push(p.id);
                    }
                }
                for r in requires {
                    collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
                }
                for r in reads {
                    collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
                }
                collect_rec_call_triggers(body, rec_fns, target, inner_bound, seen, out);
                for id in added {
                    inner_bound.remove(&id);
                }
            }
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
            }
            for i in indices {
                collect_rec_call_triggers(i, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_rec_call_triggers(d, rec_fns, target, inner_bound, seen, out);
            }
            if let Some(i) = init {
                collect_rec_call_triggers(i, rec_fns, target, inner_bound, seen, out);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => {
            collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
        }
        TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn stmts_call_self_or_scc(
    stmts: &[TypedStmt],
    self_id: DefId,
    self_scc: Option<usize>,
    method_scc: &HashMap<DefId, Option<usize>>,
) -> bool {
    stmts.iter().any(|s| match &s.kind {
        TypedStmtKind::MethodCall { method, .. } => {
            *method == self_id
                || (self_scc.is_some() && method_scc.get(method).copied().flatten() == self_scc)
        }
        TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
            stmts_call_self_or_scc(inner, self_id, self_scc, method_scc)
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmts_call_self_or_scc(std::slice::from_ref(inner), self_id, self_scc, method_scc)
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_call_self_or_scc(then_branch, self_id, self_scc, method_scc)
                || else_branch.as_ref().is_some_and(|e| {
                    stmts_call_self_or_scc(std::slice::from_ref(e), self_id, self_scc, method_scc)
                })
        }
        TypedStmtKind::IfCase { cases } => cases
            .iter()
            .any(|(_, b, _)| stmts_call_self_or_scc(b, self_id, self_scc, method_scc)),
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::Forall { body, .. } => body
            .as_deref()
            .is_some_and(|b| stmts_call_self_or_scc(b, self_id, self_scc, method_scc)),
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .any(|c| stmts_call_self_or_scc(&c.body, self_id, self_scc, method_scc)),
        _ => false,
    })
}

fn stmts_has_empty_if_branch(stmts: &[TypedStmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch.is_empty()
                || matches!(
                    else_branch.as_deref().map(|e| &e.kind),
                    Some(TypedStmtKind::Block(b)) if b.is_empty()
                )
                || stmts_has_empty_if_branch(then_branch)
                || else_branch
                    .as_ref()
                    .is_some_and(|e| stmts_has_empty_if_branch(std::slice::from_ref(e)))
        }
        TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
            stmts_has_empty_if_branch(inner)
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmts_has_empty_if_branch(std::slice::from_ref(inner))
        }
        TypedStmtKind::IfCase { cases } => {
            cases.iter().any(|(_, b, _)| stmts_has_empty_if_branch(b))
        }
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::Forall { body, .. } => {
            body.as_deref().is_some_and(stmts_has_empty_if_branch)
        }
        TypedStmtKind::Match { cases, .. } => {
            cases.iter().any(|c| stmts_has_empty_if_branch(&c.body))
        }
        _ => false,
    })
}

fn mentions_local(expr: &TypedExpr, target: LocalId) -> bool {
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    locals.contains(&target)
}

fn mentions_valid_target(
    expr: &TypedExpr,
    target: LocalId,
    inner_bound: &HashSet<LocalId>,
) -> bool {
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    locals.contains(&target) && inner_bound.is_disjoint(&locals)
}

fn is_inductive_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Nat | Ty::Int | Ty::Ordinal | Ty::Seq(_) | Ty::Datatype { .. }
    )
}

fn build_decreases_lt(smaller: &TypedExpr, larger: &TypedExpr, ty: &Ty) -> Option<TypedExpr> {
    let sp = larger.span;
    let zero = TypedExpr {
        kind: TypedExprKind::IntLit("0".to_owned()),
        ty: Ty::Int,
        span: sp,
    };
    match ty.unwrap_subset_base() {
        Ty::Nat | Ty::Int | Ty::Ordinal => {
            let non_neg = TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(zero),
                    right: Box::new(smaller.clone()),
                },
                ty: Ty::Bool,
                span: sp,
            };
            let lt = TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Lt,
                    left: Box::new(smaller.clone()),
                    right: Box::new(larger.clone()),
                },
                ty: Ty::Bool,
                span: sp,
            };
            Some(and_expr(non_neg, lt))
        }
        Ty::Seq(_) => {
            let s_len = TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(smaller.clone())),
                ty: Ty::Nat,
                span: sp,
            };
            let l_len = TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(larger.clone())),
                ty: Ty::Nat,
                span: sp,
            };
            Some(TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Lt,
                    left: Box::new(s_len),
                    right: Box::new(l_len),
                },
                ty: Ty::Bool,
                span: sp,
            })
        }
        Ty::Datatype { .. } => Some(TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::DecreasesTo,
                left: Box::new(smaller.clone()),
                right: Box::new(larger.clone()),
            },
            ty: Ty::Bool,
            span: sp,
        }),
        _ => None,
    }
}

fn and_expr(left: TypedExpr, right: TypedExpr) -> TypedExpr {
    let sp = left.span;
    TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::And,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty: Ty::Bool,
        span: sp,
    }
}

fn or_expr(left: TypedExpr, right: TypedExpr) -> TypedExpr {
    let sp = left.span;
    TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Or,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty: Ty::Bool,
        span: sp,
    }
}

fn subst_local_var_decl_default(v: &mut VarDeclHir, target: LocalId, rep: &TypedExpr) {
    if let Some(def) = &mut v.default {
        **def = subst_local(def, target, rep);
    }
}

fn subst_local_pattern(pat: &mut TypedPattern, target: LocalId, rep: &TypedExpr) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => subst_local_var_decl_default(v, target, rep),
        TypedPattern::Lit(e) => *e = subst_local(e, target, rep),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                subst_local_pattern(a, target, rep);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            subst_local_pattern(left, target, rep);
            subst_local_pattern(right, target, rep);
        }
    }
}

fn subst_local_assign_lhs(lhs: &mut TypedAssignLhs, target: LocalId, rep: &TypedExpr) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            if *id == target
                && let TypedExprKind::Local(rep_id, rep_name) = &rep.kind
            {
                *id = *rep_id;
                name.clone_from(rep_name);
            }
        }
        TypedAssignLhs::Field { receiver, .. } => {
            **receiver = subst_local(receiver, target, rep);
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            **receiver = subst_local(receiver, target, rep);
            for i in indices {
                *i = subst_local(i, target, rep);
            }
        }
    }
}

fn subst_local_stmts(stmts: &mut [TypedStmt], target: LocalId, rep: &TypedExpr) -> bool {
    let mut shadowed = false;
    for s in stmts {
        if shadowed {
            break;
        }
        shadowed = subst_local_stmt(s, target, rep);
    }
    shadowed
}

#[allow(clippy::too_many_lines)]
fn subst_local_stmt(stmt: &mut TypedStmt, target: LocalId, rep: &TypedExpr) -> bool {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => {
            subst_local_stmts(xs, target, rep);
            false
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars.iter_mut() {
                subst_local_var_decl_default(v, target, rep);
            }
            let binds_target = vars.iter().any(|v| v.id == target);
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            *e = subst_local(e, target, rep);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) if !binds_target => {
                    *e = subst_local(e, target, rep);
                }
                Some(TypedVarInit::SuchThat { .. }) | None => {}
            }
            binds_target
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                subst_local_assign_lhs(l, target, rep);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    *e = subst_local(e, target, rep);
                }
            }
            false
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                subst_local_assign_lhs(l, target, rep);
            }
            *predicate = subst_local(predicate, target, rep);
            false
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            if let Some(k) = prefix_k {
                **k = subst_local(k, target, rep);
            }
            if let Some(r) = receiver {
                *r = subst_local(r, target, rep);
            }
            for a in args {
                *a = subst_local(a, target, rep);
            }
            for o in outs {
                subst_local_assign_lhs(o, target, rep);
            }
            false
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            *e = subst_local(e, target, rep);
            false
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                *c = subst_local(c, target, rep);
            }
            subst_local_stmts(then_branch, target, rep);
            if let Some(el) = else_branch {
                subst_local_stmt(el, target, rep);
            }
            false
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                *g = subst_local(g, target, rep);
                subst_local_stmts(b, target, rep);
            }
            false
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            if let Some(c) = cond {
                *c = subst_local(c, target, rep);
            }
            for i in invariants {
                i.expr = subst_local(&i.expr, target, rep);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    *e = subst_local(e, target, rep);
                }
            }
            for m in modifies {
                *m = subst_local(m, target, rep);
            }
            if let Some(b) = body {
                subst_local_stmts(b, target, rep);
            }
            false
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
            subst_local_var_decl_default(var, target, rep);
            *start = subst_local(start, target, rep);
            if let Some(e) = end {
                *e = subst_local(e, target, rep);
            }
            if var.id != target {
                for i in invariants {
                    i.expr = subst_local(&i.expr, target, rep);
                }
                for d in decreases {
                    if let TypedDecreases::Expr(e) = d {
                        *e = subst_local(e, target, rep);
                    }
                }
                for m in modifies {
                    *m = subst_local(m, target, rep);
                }
                if let Some(b) = body {
                    subst_local_stmts(b, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            *scrutinee = subst_local(scrutinee, target, rep);
            for c in cases {
                subst_local_pattern(&mut c.pattern, target, rep);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                if !pat_ids.contains(&target) {
                    subst_local_stmts(&mut c.body, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            *expr = subst_local(expr, target, rep);
            if let Some(blk) = by_block {
                subst_local_stmts(blk, target, rep);
            }
            false
        }
        TypedStmtKind::Expect { expr, msg } => {
            *expr = subst_local(expr, target, rep);
            if let Some(m) = msg {
                *m = subst_local(m, target, rep);
            }
            false
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                *dk = subst_local(dk, target, rep);
            }
            for l in lines {
                l.expr = subst_local(&l.expr, target, rep);
                if let Some(lk) = &mut l.op_k {
                    *lk = subst_local(lk, target, rep);
                }
                for h in &mut l.hints {
                    subst_local_stmts(h, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders.iter_mut() {
                subst_local_var_decl_default(b, target, rep);
            }
            if binders.iter().all(|b| b.id != target) {
                if let Some(r) = range {
                    *r = subst_local(r, target, rep);
                }
                for e in ensures {
                    *e = subst_local(e, target, rep);
                }
                if let Some(b) = body {
                    subst_local_stmts(b, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            for v in values {
                *v = subst_local(v, target, rep);
            }
            false
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            subst_local_stmt(inner, target, rep);
            false
        }
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                e.expr = subst_local(&e.expr, target, rep);
            }
            subst_local_stmts(body, target, rep);
            false
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => false,
    }
}

#[allow(clippy::too_many_lines)]
fn subst_local(expr: &TypedExpr, target: LocalId, rep: &TypedExpr) -> TypedExpr {
    let mut out = expr.clone();
    match &mut out.kind {
        TypedExprKind::Local(id, _) => {
            if *id == target {
                return rep.clone();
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            **e = subst_local(e, target, rep);
        }
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            **left = subst_local(left, target, rep);
            **right = subst_local(right, target, rep);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            **k = subst_local(k, target, rep);
            **left = subst_local(left, target, rep);
            **right = subst_local(right, target, rep);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            **first = subst_local(first, target, rep);
            for (_, r) in ops {
                *r = subst_local(r, target, rep);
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
                *x = subst_local(x, target, rep);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                *k = subst_local(k, target, rep);
                *v = subst_local(v, target, rep);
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
            for b in binders.iter_mut() {
                subst_local_var_decl_default(b, target, rep);
            }
            if binders.iter().all(|b| b.id != target) {
                if let Some(r) = range {
                    **r = subst_local(r, target, rep);
                }
                if let Some(t) = term {
                    **t = subst_local(t, target, rep);
                }
                if let Some(v) = map_val {
                    **v = subst_local(v, target, rep);
                }
                for tg in triggers {
                    for t in tg {
                        *t = subst_local(t, target, rep);
                    }
                }
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            **receiver = subst_local(receiver, target, rep);
            for (_, v) in updates {
                *v = subst_local(v, target, rep);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                **k = subst_local(k, target, rep);
            }
            if let Some(r) = receiver {
                **r = subst_local(r, target, rep);
            }
            for a in args {
                *a = subst_local(a, target, rep);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            **callee = subst_local(callee, target, rep);
            for a in args {
                *a = subst_local(a, target, rep);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            **receiver = subst_local(receiver, target, rep);
            **index = subst_local(index, target, rep);
            **value = subst_local(value, target, rep);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            **receiver = subst_local(receiver, target, rep);
            if let Some(s) = start {
                **s = subst_local(s, target, rep);
            }
            if let Some(e) = end {
                **e = subst_local(e, target, rep);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            **cond = subst_local(cond, target, rep);
            **then_branch = subst_local(then_branch, target, rep);
            **else_branch = subst_local(else_branch, target, rep);
        }
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            for v in vars.iter_mut() {
                subst_local_var_decl_default(v, target, rep);
            }
            let binds_target = vars.iter().any(|v| v.id == target);
            if !*is_such_that || !binds_target {
                for r in rhs {
                    *r = subst_local(r, target, rep);
                }
            }
            if !binds_target {
                **body = subst_local(body, target, rep);
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            **scrutinee = subst_local(scrutinee, target, rep);
            for c in cases {
                subst_local_pattern(&mut c.pattern, target, rep);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                if !pat_ids.contains(&target) {
                    c.body = subst_local(&c.body, target, rep);
                }
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders.iter_mut() {
                subst_local_var_decl_default(b, target, rep);
            }
            if binders.iter().all(|b| b.id != target) {
                if let Some(r) = range {
                    **r = subst_local(r, target, rep);
                }
                **body = subst_local(body, target, rep);
                for tg in triggers {
                    for t in tg {
                        *t = subst_local(t, target, rep);
                    }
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
            for p in params.iter_mut() {
                subst_local_var_decl_default(p, target, rep);
            }
            if params.iter().all(|p| p.id != target) {
                for r in requires {
                    *r = subst_local(r, target, rep);
                }
                for r in reads {
                    *r = subst_local(r, target, rep);
                }
                **body = subst_local(body, target, rep);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let shadowed = subst_local_stmt(stmt, target, rep);
            if !shadowed {
                **inner = subst_local(inner, target, rep);
            }
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                **r = subst_local(r, target, rep);
            }
            for i in indices {
                *i = subst_local(i, target, rep);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                *d = subst_local(d, target, rep);
            }
            if let Some(i) = init {
                **i = subst_local(i, target, rep);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => {
            **r = subst_local(r, target, rep);
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
    out
}

pub(crate) fn expr_mentions_any_local(expr: &TypedExpr, targets: &HashSet<LocalId>) -> bool {
    if targets.is_empty() {
        return false;
    }
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    targets.iter().any(|t| locals.contains(t))
}

#[allow(clippy::too_many_lines)]
pub(crate) fn subst_locals_with_this(
    expr: &TypedExpr,
    map: &HashMap<LocalId, TypedExpr>,
    this_rep: Option<&TypedExpr>,
) -> TypedExpr {
    if map.is_empty() && this_rep.is_none() {
        return expr.clone();
    }
    let mut out = expr.clone();
    if matches!(&out.kind, TypedExprKind::This)
        && let Some(rep) = this_rep
    {
        return rep.clone();
    }
    if let TypedExprKind::Local(id, _) = &out.kind
        && let Some(rep) = map.get(id)
    {
        return rep.clone();
    }
    match &mut out.kind {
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            **e = subst_locals_with_this(e, map, this_rep);
        }
        TypedExprKind::Binary { left, right, .. } => {
            **left = subst_locals_with_this(left, map, this_rep);
            **right = subst_locals_with_this(right, map, this_rep);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            **k = subst_locals_with_this(k, map, this_rep);
            **left = subst_locals_with_this(left, map, this_rep);
            **right = subst_locals_with_this(right, map, this_rep);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            **first = subst_locals_with_this(first, map, this_rep);
            for (_, r) in ops {
                *r = subst_locals_with_this(r, map, this_rep);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => {
            **r = subst_locals_with_this(r, map, this_rep);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                *x = subst_locals_with_this(x, map, this_rep);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            **len = subst_locals_with_this(len, map, this_rep);
            **init = subst_locals_with_this(init, map, this_rep);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                *k = subst_locals_with_this(k, map, this_rep);
                *v = subst_locals_with_this(v, map, this_rep);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                **k = subst_locals_with_this(k, map, this_rep);
            }
            if let Some(r) = receiver {
                **r = subst_locals_with_this(r, map, this_rep);
            }
            for a in args {
                *a = subst_locals_with_this(a, map, this_rep);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            **callee = subst_locals_with_this(callee, map, this_rep);
            for a in args {
                *a = subst_locals_with_this(a, map, this_rep);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            **receiver = subst_locals_with_this(receiver, map, this_rep);
            for (_, v) in updates {
                *v = subst_locals_with_this(v, map, this_rep);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            **receiver = subst_locals_with_this(receiver, map, this_rep);
            for i in indices {
                *i = subst_locals_with_this(i, map, this_rep);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            **receiver = subst_locals_with_this(receiver, map, this_rep);
            **index = subst_locals_with_this(index, map, this_rep);
            **value = subst_locals_with_this(value, map, this_rep);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            **receiver = subst_locals_with_this(receiver, map, this_rep);
            if let Some(s) = start {
                **s = subst_locals_with_this(s, map, this_rep);
            }
            if let Some(e) = end {
                **e = subst_locals_with_this(e, map, this_rep);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            **cond = subst_locals_with_this(cond, map, this_rep);
            **then_branch = subst_locals_with_this(then_branch, map, this_rep);
            **else_branch = subst_locals_with_this(else_branch, map, this_rep);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                *r = subst_locals_with_this(r, map, this_rep);
            }
            let mut inner_map = map.clone();
            for v in vars {
                inner_map.remove(&v.id);
            }
            **body = subst_locals_with_this(body, &inner_map, this_rep);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            let mut inner_map = map.clone();
            for b in binders {
                inner_map.remove(&b.id);
            }
            if let Some(r) = range {
                **r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            **body = subst_locals_with_this(body, &inner_map, this_rep);
            for tg in triggers {
                for t in tg {
                    *t = subst_locals_with_this(t, &inner_map, this_rep);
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
            let mut inner_map = map.clone();
            for p in params {
                inner_map.remove(&p.id);
            }
            for r in requires {
                *r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            for r in reads {
                *r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            **body = subst_locals_with_this(body, &inner_map, this_rep);
        }
        _ => {}
    }
    out
}
