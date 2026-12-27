use bayleaf_core::Span;

use crate::model::hir::{
    FunctionHir, MethodHir, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr,
    TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::types::LocalId;

/// Exhaustive visitor over typed HIR expressions, statements, patterns, and L-values.
pub trait HirVisitor {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        walk_stmt(self, stmt);
    }

    fn visit_pattern(&mut self, pat: &TypedPattern) {
        walk_pattern(self, pat);
    }

    fn visit_assign_lhs(&mut self, lhs: &TypedAssignLhs) {
        walk_assign_lhs(self, lhs);
    }

    fn visit_assign_rhs(&mut self, rhs: &TypedAssignRhs) {
        walk_assign_rhs(self, rhs);
    }

    fn visit_var_init(&mut self, init: &TypedVarInit) {
        walk_var_init(self, init);
    }

    fn visit_decreases(&mut self, dec: &TypedDecreases) {
        walk_decreases(self, dec);
    }

    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        if let Some(def) = &var.default {
            self.visit_expr(def);
        }
    }
}

#[allow(clippy::too_many_lines)]
pub fn walk_expr<V: HirVisitor + ?Sized>(visitor: &mut V, expr: &TypedExpr) {
    match &expr.kind {
        TypedExprKind::ConstRef(_, _, Some(r), _) => {
            visitor.visit_expr(r);
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(..)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
        TypedExprKind::Tuple(elems)
        | TypedExprKind::SeqDisplay(elems)
        | TypedExprKind::SetDisplay { elems, .. }
        | TypedExprKind::MultiSetDisplay(elems)
        | TypedExprKind::DatatypeCtor { args: elems, .. }
        | TypedExprKind::NewObject { args: elems, .. }
        | TypedExprKind::FpBuiltin(_, _, elems)
        | TypedExprKind::Unchanged { exprs: elems, .. } => {
            for e in elems {
                visitor.visit_expr(e);
            }
        }
        TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            visitor.visit_expr(e);
        }
        TypedExprKind::SeqComprehension { len, init } => {
            visitor.visit_expr(len);
            visitor.visit_expr(init);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, val) in entries {
                visitor.visit_expr(k);
                visitor.visit_expr(val);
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
                visitor.visit_var_decl(b);
            }
            if let Some(r) = range {
                visitor.visit_expr(r);
            }
            if let Some(t) = term {
                visitor.visit_expr(t);
            }
            if let Some(mv) = map_val {
                visitor.visit_expr(mv);
            }
            for tr in triggers {
                for e in tr {
                    visitor.visit_expr(e);
                }
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            visitor.visit_expr(left);
            visitor.visit_expr(right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            visitor.visit_expr(k);
            visitor.visit_expr(left);
            visitor.visit_expr(right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            visitor.visit_expr(first);
            for (_, rhs) in ops {
                visitor.visit_expr(rhs);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            visitor.visit_expr(receiver);
            for (_, val) in updates {
                visitor.visit_expr(val);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            prefix_k,
            args,
            ..
        } => {
            if let Some(r) = receiver {
                visitor.visit_expr(r);
            }
            if let Some(k) = prefix_k {
                visitor.visit_expr(k);
            }
            for a in args {
                visitor.visit_expr(a);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            visitor.visit_expr(callee);
            for a in args {
                visitor.visit_expr(a);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            visitor.visit_expr(receiver);
            for i in indices {
                visitor.visit_expr(i);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            visitor.visit_expr(receiver);
            visitor.visit_expr(index);
            visitor.visit_expr(value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            visitor.visit_expr(receiver);
            if let Some(s) = start {
                visitor.visit_expr(s);
            }
            if let Some(e) = end {
                visitor.visit_expr(e);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visitor.visit_expr(cond);
            visitor.visit_expr(then_branch);
            visitor.visit_expr(else_branch);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                visitor.visit_var_decl(v);
            }
            for r in rhs {
                visitor.visit_expr(r);
            }
            visitor.visit_expr(body);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            visitor.visit_expr(scrutinee);
            for c in cases {
                visitor.visit_pattern(&c.pattern);
                visitor.visit_expr(&c.body);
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
                visitor.visit_var_decl(b);
            }
            if let Some(r) = range {
                visitor.visit_expr(r);
            }
            visitor.visit_expr(body);
            for tr in triggers {
                for e in tr {
                    visitor.visit_expr(e);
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
                visitor.visit_var_decl(p);
            }
            for r in requires {
                visitor.visit_expr(r);
            }
            for r in reads {
                visitor.visit_expr(r);
            }
            visitor.visit_expr(body);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            visitor.visit_stmt(stmt);
            visitor.visit_expr(inner);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                visitor.visit_expr(r);
            }
            for i in indices {
                visitor.visit_expr(i);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                visitor.visit_expr(d);
            }
            if let Some(i) = init {
                visitor.visit_expr(i);
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
pub fn walk_stmt<V: HirVisitor + ?Sized>(visitor: &mut V, stmt: &TypedStmt) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                visitor.visit_stmt(s);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                visitor.visit_var_decl(v);
            }
            if let Some(i) = init {
                visitor.visit_var_init(i);
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                visitor.visit_assign_lhs(l);
            }
            for r in rhs {
                visitor.visit_assign_rhs(r);
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                visitor.visit_assign_lhs(l);
            }
            visitor.visit_expr(predicate);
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
                visitor.visit_expr(r);
            }
            if let Some(k) = prefix_k {
                visitor.visit_expr(k);
            }
            for a in args {
                visitor.visit_expr(a);
            }
            for o in outs {
                visitor.visit_assign_lhs(o);
            }
            for s in by_block.iter().flatten() {
                visitor.visit_stmt(s);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            visitor.visit_expr(e);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                visitor.visit_expr(c);
            }
            for s in then_branch {
                visitor.visit_stmt(s);
            }
            if let Some(eb) = else_branch {
                visitor.visit_stmt(eb);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, body, _) in cases {
                visitor.visit_expr(g);
                for s in body {
                    visitor.visit_stmt(s);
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
                visitor.visit_expr(c);
            }
            for inv in invariants {
                visitor.visit_expr(&inv.expr);
            }
            for d in decreases {
                visitor.visit_decreases(d);
            }
            for m in modifies {
                visitor.visit_expr(m);
            }
            if let Some(b) = body {
                for s in b {
                    visitor.visit_stmt(s);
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
            visitor.visit_var_decl(var);
            visitor.visit_expr(start);
            if let Some(e) = end {
                visitor.visit_expr(e);
            }
            for inv in invariants {
                visitor.visit_expr(&inv.expr);
            }
            for d in decreases {
                visitor.visit_decreases(d);
            }
            for m in modifies {
                visitor.visit_expr(m);
            }
            if let Some(b) = body {
                for s in b {
                    visitor.visit_stmt(s);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            visitor.visit_expr(scrutinee);
            for c in cases {
                visitor.visit_pattern(&c.pattern);
                for s in &c.body {
                    visitor.visit_stmt(s);
                }
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            visitor.visit_expr(expr);
            if let Some(b) = by_block {
                for s in b {
                    visitor.visit_stmt(s);
                }
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            visitor.visit_expr(expr);
            if let Some(m) = msg {
                visitor.visit_expr(m);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(k) = default_op_k {
                visitor.visit_expr(k);
            }
            for l in lines {
                visitor.visit_expr(&l.expr);
                if let Some(k) = &l.op_k {
                    visitor.visit_expr(k);
                }
                for h in &l.hints {
                    for s in h {
                        visitor.visit_stmt(s);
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
                visitor.visit_var_decl(b);
            }
            if let Some(r) = range {
                visitor.visit_expr(r);
            }
            for e in ensures {
                visitor.visit_expr(e);
            }
            if let Some(b) = body {
                for s in b {
                    visitor.visit_stmt(s);
                }
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for val in values {
                visitor.visit_expr(val);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            visitor.visit_stmt(inner);
        }
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                visitor.visit_expr(m);
            }
            for cl in ensures {
                visitor.visit_expr(&cl.expr);
            }
            for s in body {
                visitor.visit_stmt(s);
            }
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

pub fn walk_pattern<V: HirVisitor + ?Sized>(visitor: &mut V, pat: &TypedPattern) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => visitor.visit_var_decl(v),
        TypedPattern::Lit(e) => visitor.visit_expr(e),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                visitor.visit_pattern(a);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            visitor.visit_pattern(left);
            visitor.visit_pattern(right);
        }
    }
}

pub fn walk_assign_lhs<V: HirVisitor + ?Sized>(visitor: &mut V, lhs: &TypedAssignLhs) {
    match lhs {
        TypedAssignLhs::Local(..) => {}
        TypedAssignLhs::Field { receiver, .. } => visitor.visit_expr(receiver),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            visitor.visit_expr(receiver);
            for i in indices {
                visitor.visit_expr(i);
            }
        }
    }
}

pub fn walk_assign_rhs<V: HirVisitor + ?Sized>(visitor: &mut V, rhs: &TypedAssignRhs) {
    match rhs {
        TypedAssignRhs::Expr(e) => visitor.visit_expr(e),
        TypedAssignRhs::Havoc(_) => {}
    }
}

pub fn walk_var_init<V: HirVisitor + ?Sized>(visitor: &mut V, init: &TypedVarInit) {
    match init {
        TypedVarInit::Assign(rhs) => {
            for r in rhs {
                visitor.visit_assign_rhs(r);
            }
        }
        TypedVarInit::SuchThat {
            predicate: pred, ..
        } => visitor.visit_expr(pred),
    }
}

pub fn walk_decreases<V: HirVisitor + ?Sized>(visitor: &mut V, dec: &TypedDecreases) {
    match dec {
        TypedDecreases::Star(_) => {}
        TypedDecreases::Expr(e) => visitor.visit_expr(e),
    }
}

/// Visits the specification and the body of a function, but not its `by method` body.
pub fn walk_function(v: &mut (impl HirVisitor + ?Sized), f: &FunctionHir) {
    let clauses = f.requires.iter().chain(&f.ensures).map(|c| &c.expr);
    for e in clauses.chain(&f.reads).chain(&f.body) {
        v.visit_expr(e);
    }
    for d in &f.decreases {
        v.visit_decreases(d);
    }
}

/// Visits the specification and the body of a method.
pub fn walk_method(v: &mut (impl HirVisitor + ?Sized), m: &MethodHir) {
    let clauses = m.requires.iter().chain(&m.ensures).map(|c| &c.expr);
    for e in clauses.chain(&m.reads).chain(&m.modifies) {
        v.visit_expr(e);
    }
    for d in &m.decreases {
        v.visit_decreases(d);
    }
    for stmt in m.body.iter().flatten() {
        v.visit_stmt(stmt);
    }
}

struct HideFinder(bool);

impl HirVisitor for HideFinder {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        self.0 |= matches!(stmt.kind, TypedStmtKind::Hide { .. });
        if !self.0 {
            walk_stmt(self, stmt);
        }
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        if !self.0 {
            walk_expr(self, expr);
        }
    }
}

/// Whether the specification or the body of a function, but not its `by method` body, has a `hide`
/// statement.
#[must_use]
pub fn function_contains_hide(f: &FunctionHir) -> bool {
    let mut finder = HideFinder(false);
    walk_function(&mut finder, f);
    finder.0
}

/// Whether the specification or the body of a method has a `hide` statement.
#[must_use]
pub fn method_contains_hide(m: &MethodHir) -> bool {
    let mut finder = HideFinder(false);
    walk_method(&mut finder, m);
    finder.0
}

#[must_use]
pub fn statements_contain_hide(stmts: &[TypedStmt]) -> bool {
    let mut finder = HideFinder(false);
    for stmt in stmts {
        finder.visit_stmt(stmt);
    }
    finder.0
}

/// The variables of `if x :| P { body }`, which resolution declares at the start of `body`.
pub fn guard_vars(body: &[TypedStmt], guard: Span) -> impl Iterator<Item = LocalId> {
    let vars = match body.first() {
        Some(TypedStmt {
            kind:
                TypedStmtKind::VarDecl {
                    vars,
                    init: Some(TypedVarInit::SuchThat { .. }),
                },
            span,
        }) if *span == guard => vars.as_slice(),
        _ => &[],
    };
    vars.iter().map(|v| v.id)
}

pub struct PatternVars(pub Vec<(LocalId, String)>);

impl HirVisitor for PatternVars {
    fn visit_pattern(&mut self, pat: &TypedPattern) {
        walk_pattern(self, pat);
    }

    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        self.0.push((var.id, var.name.clone()));
    }
}
