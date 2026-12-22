pub mod desugar;
pub mod induction;
pub mod triggers;

use bayleaf_core::DafnyOptions;
use bayleaf_resolve::{
    LocalId, ResolvedProgram, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr,
    TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};

use crate::desugar::desugar_program_with_id;
use crate::induction::inject_lemma_induction_with_id;
use crate::triggers::rewrite_quantifiers_and_triggers_with_id;

/// Post-resolution rewritten HIR program ready for Boogie lowering.
#[derive(Debug, Default, Clone)]
pub struct RewrittenProgram {
    pub program: ResolvedProgram,
}

/// Apply post-resolution rewrites (chained rels, match flattening, `for` desugaring,
/// `calc`/`forall`/`assert by`, quantifier normalization & auto-triggers, lemma induction).
#[must_use]
pub fn rewrite_program(prog: &ResolvedProgram, opts: &DafnyOptions) -> RewrittenProgram {
    let mut rewritten = prog.clone();
    let mut next_local_id = next_local_id_for_program(&rewritten);
    desugar_program_with_id(&mut rewritten, &mut next_local_id);
    inject_lemma_induction_with_id(
        &mut rewritten,
        opts.manual_lemma_induction,
        opts.induction_mode,
        &mut next_local_id,
    );
    rewrite_quantifiers_and_triggers_with_id(
        &mut rewritten,
        opts.manual_triggers,
        &mut next_local_id,
    );
    rewritten.next_local_id = next_local_id;
    RewrittenProgram { program: rewritten }
}

#[allow(clippy::too_many_lines)]
pub(crate) fn next_local_id_for_program(prog: &ResolvedProgram) -> u32 {
    let mut max_id: Option<u32> = None;
    for dt in &prog.datatypes {
        for ctor in &dt.ctors {
            for field in &ctor.params {
                record_local_id(&mut max_id, field.id);
                if let Some(def) = &field.default {
                    max_local_in_expr(def, &mut max_id);
                }
            }
        }
    }
    for sub in &prog.subsets {
        max_local_in_var_decl(&sub.binder, &mut max_id);
        max_local_in_expr(&sub.constraint, &mut max_id);
        if let TypedWitness::Expr(w) = &sub.witness {
            max_local_in_expr(w, &mut max_id);
        }
    }
    for nt in &prog.newtypes {
        if let Some(binder) = &nt.binder {
            max_local_in_var_decl(binder, &mut max_id);
        }
        if let Some(constraint) = &nt.constraint {
            max_local_in_expr(constraint, &mut max_id);
        }
        if let TypedWitness::Expr(w) = &nt.witness {
            max_local_in_expr(w, &mut max_id);
        }
    }
    for c in &prog.consts {
        if let Some(init) = &c.init {
            max_local_in_expr(init, &mut max_id);
        }
    }
    for f in &prog.functions {
        if let Some(this_p) = &f.this_param {
            max_local_in_var_decl(this_p, &mut max_id);
        }
        for p in &f.params {
            max_local_in_var_decl(p, &mut max_id);
        }
        if let Some(ret) = &f.return_var {
            max_local_in_var_decl(ret, &mut max_id);
        }
        for req in &f.requires {
            max_local_in_expr(&req.expr, &mut max_id);
        }
        for ens in &f.ensures {
            max_local_in_expr(&ens.expr, &mut max_id);
        }
        for r in &f.reads {
            max_local_in_expr(r, &mut max_id);
        }
        for d in &f.decreases {
            if let TypedDecreases::Expr(e) = d {
                max_local_in_expr(e, &mut max_id);
            }
        }
        if let Some(body) = &f.body {
            max_local_in_expr(body, &mut max_id);
        }
        if let Some(stmts) = &f.by_method {
            max_local_in_stmts(stmts, &mut max_id);
        }
    }
    for m in &prog.methods {
        if let Some(this_p) = &m.this_param {
            max_local_in_var_decl(this_p, &mut max_id);
        }
        for p in &m.params {
            max_local_in_var_decl(p, &mut max_id);
        }
        for r in &m.returns {
            max_local_in_var_decl(r, &mut max_id);
        }
        for req in &m.requires {
            max_local_in_expr(&req.expr, &mut max_id);
        }
        for ens in &m.ensures {
            max_local_in_expr(&ens.expr, &mut max_id);
        }
        for r in &m.reads {
            max_local_in_expr(r, &mut max_id);
        }
        for md in &m.modifies {
            max_local_in_expr(md, &mut max_id);
        }
        for d in &m.decreases {
            if let TypedDecreases::Expr(e) = d {
                max_local_in_expr(e, &mut max_id);
            }
        }
        if let Some(body) = &m.body {
            max_local_in_stmts(body, &mut max_id);
        }
    }
    max_id
        .map_or(0, |id| id.saturating_add(1))
        .max(prog.next_local_id)
}

fn record_local_id(max_id: &mut Option<u32>, id: LocalId) {
    *max_id = Some(max_id.map_or(id.0, |prev| prev.max(id.0)));
}

fn max_local_in_var_decl(v: &VarDeclHir, max_id: &mut Option<u32>) {
    record_local_id(max_id, v.id);
    if let Some(def) = &v.default {
        max_local_in_expr(def, max_id);
    }
}

fn max_local_in_pattern(pat: &TypedPattern, max_id: &mut Option<u32>) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => max_local_in_var_decl(v, max_id),
        TypedPattern::Lit(e) => max_local_in_expr(e, max_id),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                max_local_in_pattern(a, max_id);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            max_local_in_pattern(left, max_id);
            max_local_in_pattern(right, max_id);
        }
    }
}

fn max_local_in_assign_lhs(lhs: &TypedAssignLhs, max_id: &mut Option<u32>) {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => record_local_id(max_id, *id),
        TypedAssignLhs::Field { receiver, .. } => max_local_in_expr(receiver, max_id),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            max_local_in_expr(receiver, max_id);
            for i in indices {
                max_local_in_expr(i, max_id);
            }
        }
    }
}

fn max_local_in_stmts(stmts: &[TypedStmt], max_id: &mut Option<u32>) {
    for s in stmts {
        max_local_in_stmt(s, max_id);
    }
}

#[allow(clippy::too_many_lines)]
fn max_local_in_stmt(stmt: &TypedStmt, max_id: &mut Option<u32>) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => max_local_in_stmts(xs, max_id),
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                max_local_in_var_decl(v, max_id);
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            max_local_in_expr(e, max_id);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => max_local_in_expr(e, max_id),
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                max_local_in_assign_lhs(l, max_id);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    max_local_in_expr(e, max_id);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                max_local_in_assign_lhs(l, max_id);
            }
            max_local_in_expr(predicate, max_id);
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            if let Some(k) = prefix_k {
                max_local_in_expr(k, max_id);
            }
            if let Some(r) = receiver {
                max_local_in_expr(r, max_id);
            }
            for a in args {
                max_local_in_expr(a, max_id);
            }
            for o in outs {
                max_local_in_assign_lhs(o, max_id);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            max_local_in_expr(e, max_id);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                max_local_in_expr(c, max_id);
            }
            max_local_in_stmts(then_branch, max_id);
            if let Some(el) = else_branch {
                max_local_in_stmt(el, max_id);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                max_local_in_expr(g, max_id);
                max_local_in_stmts(b, max_id);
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
                max_local_in_expr(c, max_id);
            }
            for i in invariants {
                max_local_in_expr(&i.expr, max_id);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    max_local_in_expr(e, max_id);
                }
            }
            for m in modifies {
                max_local_in_expr(m, max_id);
            }
            if let Some(b) = body {
                max_local_in_stmts(b, max_id);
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
            max_local_in_var_decl(var, max_id);
            max_local_in_expr(start, max_id);
            if let Some(e) = end {
                max_local_in_expr(e, max_id);
            }
            for i in invariants {
                max_local_in_expr(&i.expr, max_id);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    max_local_in_expr(e, max_id);
                }
            }
            for m in modifies {
                max_local_in_expr(m, max_id);
            }
            if let Some(b) = body {
                max_local_in_stmts(b, max_id);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            max_local_in_expr(scrutinee, max_id);
            for c in cases {
                max_local_in_pattern(&c.pattern, max_id);
                max_local_in_stmts(&c.body, max_id);
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            max_local_in_expr(expr, max_id);
            if let Some(blk) = by_block {
                max_local_in_stmts(blk, max_id);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            max_local_in_expr(expr, max_id);
            if let Some(m) = msg {
                max_local_in_expr(m, max_id);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                max_local_in_expr(dk, max_id);
            }
            for l in lines {
                max_local_in_expr(&l.expr, max_id);
                if let Some(lk) = &l.op_k {
                    max_local_in_expr(lk, max_id);
                }
                for h in &l.hints {
                    max_local_in_stmts(h, max_id);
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
                max_local_in_var_decl(b, max_id);
            }
            if let Some(r) = range {
                max_local_in_expr(r, max_id);
            }
            for e in ensures {
                max_local_in_expr(e, max_id);
            }
            if let Some(b) = body {
                max_local_in_stmts(b, max_id);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            for v in values {
                max_local_in_expr(v, max_id);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => max_local_in_stmt(inner, max_id),
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                max_local_in_expr(&e.expr, max_id);
            }
            max_local_in_stmts(body, max_id);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn max_local_in_expr(expr: &TypedExpr, max_id: &mut Option<u32>) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => record_local_id(max_id, *id),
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => max_local_in_expr(e, max_id),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            max_local_in_expr(left, max_id);
            max_local_in_expr(right, max_id);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            max_local_in_expr(first, max_id);
            for (_, r) in ops {
                max_local_in_expr(r, max_id);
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
                max_local_in_expr(x, max_id);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                max_local_in_expr(k, max_id);
                max_local_in_expr(v, max_id);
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
                max_local_in_var_decl(b, max_id);
            }
            if let Some(r) = range {
                max_local_in_expr(r, max_id);
            }
            if let Some(t) = term {
                max_local_in_expr(t, max_id);
            }
            if let Some(v) = map_val {
                max_local_in_expr(v, max_id);
            }
            for tg in triggers {
                for t in tg {
                    max_local_in_expr(t, max_id);
                }
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            max_local_in_expr(receiver, max_id);
            for (_, v) in updates {
                max_local_in_expr(v, max_id);
            }
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            max_local_in_expr(k, max_id);
            max_local_in_expr(left, max_id);
            max_local_in_expr(right, max_id);
        }
        TypedExprKind::FunctionCall {
            receiver,
            prefix_k,
            args,
            ..
        } => {
            if let Some(k) = prefix_k {
                max_local_in_expr(k, max_id);
            }
            if let Some(r) = receiver {
                max_local_in_expr(r, max_id);
            }
            for a in args {
                max_local_in_expr(a, max_id);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            max_local_in_expr(callee, max_id);
            for a in args {
                max_local_in_expr(a, max_id);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            max_local_in_expr(receiver, max_id);
            max_local_in_expr(index, max_id);
            max_local_in_expr(value, max_id);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            max_local_in_expr(receiver, max_id);
            if let Some(s) = start {
                max_local_in_expr(s, max_id);
            }
            if let Some(e) = end {
                max_local_in_expr(e, max_id);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            max_local_in_expr(cond, max_id);
            max_local_in_expr(then_branch, max_id);
            max_local_in_expr(else_branch, max_id);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                max_local_in_var_decl(v, max_id);
            }
            for r in rhs {
                max_local_in_expr(r, max_id);
            }
            max_local_in_expr(body, max_id);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            max_local_in_expr(scrutinee, max_id);
            for c in cases {
                max_local_in_pattern(&c.pattern, max_id);
                max_local_in_expr(&c.body, max_id);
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
                max_local_in_var_decl(b, max_id);
            }
            if let Some(r) = range {
                max_local_in_expr(r, max_id);
            }
            max_local_in_expr(body, max_id);
            for tg in triggers {
                for t in tg {
                    max_local_in_expr(t, max_id);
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
                max_local_in_var_decl(p, max_id);
            }
            for r in requires {
                max_local_in_expr(r, max_id);
            }
            for r in reads {
                max_local_in_expr(r, max_id);
            }
            max_local_in_expr(body, max_id);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            max_local_in_stmt(stmt, max_id);
            max_local_in_expr(inner, max_id);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                max_local_in_expr(r, max_id);
            }
            for i in indices {
                max_local_in_expr(i, max_id);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                max_local_in_expr(d, max_id);
            }
            if let Some(i) = init {
                max_local_in_expr(i, max_id);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => max_local_in_expr(r, max_id),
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

#[cfg(test)]
mod tests {
    use bayleaf_core::{SourceMap, Span};
    use bayleaf_resolve::{Ty, TypedExprKind, TypedStmtKind, resolve_units};
    use bayleaf_syntax::{BinOp, QuantKind, load_program_with_includes};

    use super::*;

    fn rewrite_src(src: &str) -> RewrittenProgram {
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        rewrite_program(&resolved, &opts)
    }

    #[test]
    fn rewrites_chained_rel_for_loop_and_triggers() {
        let src = r"
method CheckFor(s: seq<int>) returns (n: int)
  requires forall k :: 0 <= k < |s| ==> s[k] >= 0
{
  for i := 0 to |s|
    invariant 0 <= i <= |s|
  {}
  n := |s|;
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        assert!(matches!(
            m.requires[0].expr.kind,
            TypedExprKind::Quantifier { .. }
        ));
        if let TypedExprKind::Quantifier { triggers, .. } = &m.requires[0].expr.kind {
            assert_ne!(triggers.len(), 0);
        }
        let body = m.body.as_ref().expect("body");
        let TypedStmtKind::Block(stmts) = &body[0].kind else {
            panic!("expected Block for desugared for loop");
        };
        // Leading `assert start <= end`, hoisted bound local, loop var, and `While`.
        assert_eq!(stmts.len(), 4);
        assert!(matches!(stmts[0].kind, TypedStmtKind::Assert { .. }));
        assert!(matches!(stmts[1].kind, TypedStmtKind::VarDecl { .. }));
        assert!(matches!(stmts[2].kind, TypedStmtKind::VarDecl { .. }));
        assert!(matches!(stmts[3].kind, TypedStmtKind::While { .. }));
    }

    #[test]
    fn downto_for_loop_decrements_before_body_and_types_one() {
        let src = r"
newtype small = x: int | 0 <= x < 100

method CheckDownto(n: nat, b: bv8, s: small)
{
  var acc: nat := 0;
  for i: nat := n downto 0
    invariant 0 <= i <= n
  {
    acc := acc + i;
  }
  for j: bv8 := b downto 0 {}
  for k: small := s downto 0 {}
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        let body = m.body.as_ref().expect("body");

        // `for i: nat := n downto 0`: decrement must come at the start of the While body.
        let TypedStmtKind::Block(nat_loop) = &body[1].kind else {
            panic!("expected Block for nat downto loop");
        };
        let Some(TypedStmtKind::While {
            body: Some(while_body),
            ..
        }) = nat_loop.last().map(|s| &s.kind)
        else {
            panic!("expected While in desugared downto loop");
        };
        assert_eq!(while_body.len(), 2);
        let TypedStmtKind::Assign { rhs, .. } = &while_body[0].kind else {
            panic!("expected step decrement at start of downto loop body");
        };
        let TypedAssignRhs::Expr(step_expr) = &rhs[0] else {
            panic!("expected Expr step rhs");
        };
        let TypedExprKind::Binary { op, right, .. } = &step_expr.kind else {
            panic!("expected Binary step expr");
        };
        assert_eq!(*op, BinOp::Sub);
        assert_eq!(right.ty, Ty::Nat);

        // `bv8` loop: `one` must have type `Ty::BitVec(8)`.
        let TypedStmtKind::Block(bv_loop) = &body[2].kind else {
            panic!("expected Block for bv8 downto loop");
        };
        let Some(TypedStmtKind::While {
            body: Some(bv_body),
            ..
        }) = bv_loop.last().map(|s| &s.kind)
        else {
            panic!("expected While for bv8 loop");
        };
        let TypedStmtKind::Assign { rhs: bv_rhs, .. } = &bv_body[0].kind else {
            panic!("expected step assign for bv8");
        };
        let TypedAssignRhs::Expr(TypedExpr {
            kind: TypedExprKind::Binary { right: bv_one, .. },
            ..
        }) = &bv_rhs[0]
        else {
            panic!("expected Binary step expr for bv8");
        };
        assert_eq!(bv_one.ty, Ty::BitVec(8));

        // `newtype` loop: `one` must have type `Ty::Newtype { .. }`.
        let TypedStmtKind::Block(custom_loop) = &body[3].kind else {
            panic!("expected Block for newtype downto loop");
        };
        let Some(TypedStmtKind::While {
            body: Some(nt_body),
            ..
        }) = custom_loop.last().map(|s| &s.kind)
        else {
            panic!("expected While for newtype loop");
        };
        let TypedStmtKind::Assign { rhs: nt_rhs, .. } = &nt_body[0].kind else {
            panic!("expected step assign for newtype");
        };
        let TypedAssignRhs::Expr(TypedExpr {
            kind: TypedExprKind::Binary { right: nt_one, .. },
            ..
        }) = &nt_rhs[0]
        else {
            panic!("expected Binary step expr for newtype");
        };
        assert!(matches!(nt_one.ty, Ty::Newtype { .. }));
    }

    #[test]
    fn calc_combines_explies_and_rejects_unsound_neq_chains() {
        let src = r"
lemma CalcCheck(a: int, b: int, c: int, P: bool, Q: bool, R: bool)
  requires a == b && b != c
  requires P <== Q && Q == R
{
  calc {
    P;
    <== Q;
    == R;
  }
  calc != {
    a;
    b;
    c;
  }
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        let body = m.body.as_ref().expect("body");

        // First calc: `<==` and `==` combine to `Explies` (`<==`).
        let TypedStmtKind::Block(c1) = &body[0].kind else {
            panic!("expected Block for first calc");
        };
        let Some(TypedStmtKind::Assume { expr: goal1, .. }) = c1.last().map(|s| &s.kind) else {
            panic!("expected Assume summary for valid calc");
        };
        assert!(matches!(
            goal1.kind,
            TypedExprKind::Binary {
                op: BinOp::Explies,
                ..
            }
        ));

        // Second calc: `a != b != c` has two `!=` steps and must NOT emit an unsound `Assume`.
        let TypedStmtKind::Block(c2) = &body[1].kind else {
            panic!("expected Block for second calc");
        };
        assert!(
            !c2.iter()
                .any(|s| matches!(s.kind, TypedStmtKind::Assume { .. }))
        );
    }

    #[test]
    fn canonical_expr_key_erases_spans_and_respects_alpha_equiv() {
        let sp1 = Span::new(bayleaf_core::FileId(0), 1, 5);
        let sp2 = Span::new(bayleaf_core::FileId(1), 40, 80);
        let make_quant = |id: LocalId, name: &str, sp: Span| TypedExpr {
            kind: TypedExprKind::Quantifier {
                kind: QuantKind::Forall,
                binders: vec![VarDeclHir {
                    id,
                    name: name.to_owned(),
                    ty: Ty::Int,
                    is_ghost: true,
                    is_assumption: false,
                    is_new: false,
                    is_older: false,
                    default: None,
                    span: sp,
                }],
                range: None,
                body: Box::new(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(TypedExpr {
                            kind: TypedExprKind::Local(id, name.to_owned()),
                            ty: Ty::Int,
                            span: sp,
                        }),
                        right: Box::new(TypedExpr {
                            kind: TypedExprKind::Local(id, name.to_owned()),
                            ty: Ty::Int,
                            span: sp,
                        }),
                    },
                    ty: Ty::Bool,
                    span: sp,
                }),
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
        let q1 = make_quant(LocalId(10), "x", sp1);
        let q2 = make_quant(LocalId(42), "y", sp2);
        let mut k1 = String::new();
        let mut k2 = String::new();
        triggers::write_canonical_expr_key(&mut k1, &q1);
        triggers::write_canonical_expr_key(&mut k2, &q2);
        assert_eq!(k1, k2);
    }

    #[test]
    fn subset_tuple_match_uses_unwrap_subset_base() {
        let src = r"
type Pair = p: (int, int) | p.0 <= p.1

method SumPair(p: Pair) returns (r: int)
{
  match p {
    case (a, b) => r := a + b;
  }
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        let body = m.body.as_ref().expect("body");
        let TypedStmtKind::Block(stmts) = &body[0].kind else {
            panic!("expected Block for desugared match");
        };
        assert_ne!(stmts.as_slice(), []);
    }

    #[test]
    fn fresh_local_ids_advance_without_collision() {
        let src = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Len<T>(xs: List<T>): nat {
  match xs {
    case Nil => 0
    case Cons(_, t) => 1 + Len(t)
  }
}

lemma {:induction} LenNonNeg<T>(xs: List<T>)
  ensures Len(xs) >= 0
{}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        let prev_next = resolved.next_local_id;
        let rewritten = rewrite_program(&resolved, &opts);
        assert!(rewritten.program.next_local_id > prev_next);

        let lemma_m = rewritten
            .program
            .methods
            .iter()
            .find(|m| m.name == "LenNonNeg")
            .expect("LenNonNeg");
        let lemma_body = lemma_m.body.as_ref().expect("body");
        let TypedStmtKind::Assume { expr, .. } = &lemma_body[0].kind else {
            panic!("expected Assume induction hypothesis");
        };
        let TypedExprKind::Quantifier { binders, .. } = &expr.kind else {
            panic!("expected Quantifier induction hypothesis");
        };
        assert!(binders[0].id.0 >= prev_next);
        assert!(binders[0].id.0 < rewritten.program.next_local_id);
    }
}
