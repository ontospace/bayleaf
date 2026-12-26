//! The source rewrites that Dafny does before it looks for dead code.
//!
//! Dafny gives each short-circuiting expression its own branches, so that a solver query can ask
//! whether an operand is evaluated. The order of the rewrites and the positions of the new
//! statements decide which states the command prints, so this module follows
//! `RemoveShortCircuitingRewriter`, `AddByMethodRewriter` and `ProgramModifier` closely.

use std::collections::{HashMap, HashSet};
use std::mem::{replace, take};

use super::patterns::{compile_cases, constructor_names};
use bayleaf_core::{FileId, SourceMap, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BinOp, BlockStmt, BoundVar, CalcLine, CompKind, Expr, FunctionDecl,
    Ident, LoadedUnit, MatchCaseStmt, MethodDecl, Stmt, TopDecl, UnOp, VarInit,
};

pub(super) const ENTRY: &str = "testEntry";
pub(super) const INLINE: &str = "testInline";

/// The labels of the assignments in the branches of a hoisted expression.
const THEN: &str = "#then";
const ELSE: &str = "#else";
/// The length of `#thenBranch` and of `#elseBranch`.
const BRANCH_TEXT_LEN: u32 = 11;

pub(super) fn has_attr(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| a.name == name)
}

/// The tokens of the source files, to find the first and the last token of a span.
pub(super) struct Tokens(HashMap<FileId, Vec<Span>>);

impl Tokens {
    pub(super) fn new(sources: &SourceMap, unicode_char: bool) -> Self {
        let lex = |f: &bayleaf_core::SourceFile| {
            let (tokens, _) = bayleaf_syntax::lex(f.id, &f.text, unicode_char);
            let spans = tokens.into_iter().map(|t| t.span);
            (f.id, spans.filter(|s| s.start < s.end).collect())
        };
        Self(sources.files().iter().map(lex).collect())
    }

    pub(super) fn first(&self, span: Span) -> Span {
        let tokens = self.0.get(&span.file).map_or(&[][..], Vec::as_slice);
        let at = tokens.partition_point(|t| t.start < span.start);
        tokens.get(at).copied().unwrap_or(span)
    }

    pub(super) fn last(&self, span: Span) -> Span {
        let tokens = self.0.get(&span.file).map_or(&[][..], Vec::as_slice);
        let end = tokens.partition_point(|t| t.start < span.end);
        end.checked_sub(1)
            .and_then(|at| tokens.get(at))
            .copied()
            .unwrap_or(span)
    }
}

/// Rewrite the entry points and the members to inline. Returns the spans of the statements after
/// which Dafny captures the state.
pub(super) fn rewrite(units: &mut [LoadedUnit], tokens: &Tokens) -> HashSet<Span> {
    let constructors = constructor_names(units);
    let mut rewriter = Rewriter {
        tokens,
        constructors: &constructors,
        next_tmp: 0,
        next_label: 0,
        hoisted: Vec::new(),
        found: false,
        is_rhs: false,
        captured: HashSet::new(),
    };
    for unit in units {
        rewriter.decls(&mut unit.program.decls);
    }
    rewriter.captured
}

struct Rewriter<'a> {
    tokens: &'a Tokens,
    constructors: &'a HashSet<String>,
    next_tmp: usize,
    next_label: usize,
    /// The new statements to put before each statement that is being rewritten.
    hoisted: Vec<Vec<Stmt>>,
    /// Whether the current pass has already hoisted an expression. A pass hoists only one.
    found: bool,
    /// Whether the next expression is the whole right-hand side of an assignment, where a call
    /// needs no variable.
    is_rhs: bool,
    captured: HashSet<Span>,
}

impl Rewriter<'_> {
    fn decls(&mut self, decls: &mut [TopDecl]) {
        for decl in decls {
            match decl {
                TopDecl::Module(m) => self.decls(&mut m.decls),
                TopDecl::Datatype(d) => self.decls(&mut d.members),
                TopDecl::Class(d) => self.decls(&mut d.members),
                TopDecl::Trait(d) => self.decls(&mut d.members),
                TopDecl::TypeDecl(d) => self.decls(&mut d.members),
                TopDecl::Newtype(d) => self.decls(&mut d.members),
                TopDecl::Function(f) => self.function(f),
                TopDecl::Method(m) => self.method(m),
                _ => {}
            }
        }
    }

    fn method(&mut self, m: &mut MethodDecl) {
        let is_entry = has_attr(&m.attrs, ENTRY);
        if !is_entry && !has_attr(&m.attrs, INLINE) {
            return;
        }
        let goal_span = m.span;
        let Some(body) = &mut m.body else { return };
        if is_entry {
            body.stmts.insert(0, assert_true(goal_span));
        }
        self.body(body, body.span);
    }

    fn function(&mut self, f: &mut FunctionDecl) {
        let is_entry = has_attr(&f.attrs, ENTRY);
        if !is_entry && !has_attr(&f.attrs, INLINE) {
            return;
        }
        if let Some(by_method) = &mut f.by_method {
            self.body(by_method, by_method.span);
            return;
        }
        let Some(value) = &f.body else { return };
        if f.is_ghost {
            return;
        }
        let whole = f.span;
        let mut value = value.clone();
        let mut span = value.span();
        if is_entry {
            span = self.tokens.first(whole);
            value = Expr::StmtExpr {
                stmt: Box::new(assert_true(whole)),
                expr: Box::new(value),
                span,
            };
        }
        // The state after the statement of an entry is at the name of its result, if it has one.
        let returned_at = match &f.return_name {
            Some(name) if is_entry => name.span,
            _ => span,
        };
        let mut by_method = BlockStmt {
            stmts: vec![Stmt::Return {
                values: vec![value],
                span: returned_at,
            }],
            span,
        };
        self.body(&mut by_method, span);
        f.by_method = Some(by_method);
    }

    fn body(&mut self, body: &mut BlockStmt, start: Span) {
        self.next_tmp = 0;
        self.found = false;
        self.block(body);
        self.finish_stmts(&mut body.stmts);
        self.note_captured(&body.stmts);
        let initial = Stmt::Block(BlockStmt {
            stmts: Vec::new(),
            span: self.tokens.first(start),
        });
        let initial = self.label("#initial", initial);
        body.stmts.insert(0, initial);
    }

    /// A statement without effect. The state after it is at the end of `span`.
    fn end_of(&mut self, span: Span) -> Stmt {
        let nothing = Stmt::Block(BlockStmt {
            stmts: Vec::new(),
            span,
        });
        self.label("#end", nothing)
    }

    /// Mark `stmt` for the lowering, which names the state after it by the kind of the label.
    fn label(&mut self, kind: &str, stmt: Stmt) -> Stmt {
        self.next_label += 1;
        let span = stmt.span();
        Stmt::Label {
            label: Ident {
                name: format!("{kind}@{}", self.next_label),
                span,
            },
            stmt: Box::new(stmt),
            span,
        }
    }

    /// Set the final positions, and mark the states that belong to no statement of the source.
    ///
    /// The origin of a branch assignment is one token with the text `#thenBranch`. Dafny ends the
    /// statement at the last token of the value only if that token ends after this text would.
    fn finish_stmts(&mut self, stmts: &mut [Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Block(block) => self.finish_stmts(&mut block.stmts),
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.finish_stmts(&mut then_branch.stmts);
                    if let Some(els) = else_branch {
                        self.finish_stmts(std::slice::from_mut(els));
                    }
                }
                Stmt::Match { cases, span, .. } => {
                    for (index, is_checked) in compile_cases(cases, self.constructors) {
                        let check = is_checked.then(|| {
                            let nothing = Stmt::Block(BlockStmt {
                                stmts: Vec::new(),
                                span: *span,
                            });
                            self.label("#case", nothing)
                        });
                        let body = &mut cases[index].body;
                        self.finish_stmts(body);
                        body.splice(0..0, check);
                    }
                }
                Stmt::ByProof { stmt, proof } => {
                    self.finish_stmts(&mut proof.stmts);
                    let end = self.end_of(stmt.span());
                    proof.stmts.push(end);
                }
                Stmt::Assert {
                    by_block: Some(proof),
                    span,
                    ..
                }
                | Stmt::CallOrExpr {
                    by_block: Some(proof),
                    span,
                    ..
                } => {
                    self.finish_stmts(&mut proof.stmts);
                    let end = self.end_of(*span);
                    proof.stmts.push(end);
                }
                Stmt::While { body, .. } | Stmt::For { body, .. } => {
                    self.finish_stmts(body.as_mut().map_or(&mut [], |b| &mut b.stmts));
                }
                Stmt::Label {
                    label, stmt: inner, ..
                } if label.name.starts_with(THEN) || label.name.starts_with(ELSE) => {
                    let Stmt::Assign { rhs, span, .. } = &mut **inner else {
                        continue;
                    };
                    let [AssignRhs::Expr(value)] = rhs.as_slice() else {
                        continue;
                    };
                    let last = self.tokens.last(value.span());
                    if last.end > span.start + BRANCH_TEXT_LEN {
                        span.end = last.end;
                        *stmt = replace(&mut **inner, Stmt::New(last));
                    }
                }
                Stmt::Label { stmt: inner, .. } => {
                    self.finish_stmts(std::slice::from_mut(inner));
                }
                _ => {}
            }
        }
    }

    fn note_captured(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            self.note_captured_in(stmt);
        }
    }

    fn note_captured_in(&mut self, stmt: &Stmt) {
        let nested: Vec<&BlockStmt> = match stmt {
            Stmt::ByProof { stmt, proof } => {
                self.note_captured_in(stmt);
                vec![proof]
            }
            Stmt::VarDecl { init, .. } => {
                if init.is_some() {
                    self.captured.insert(stmt.span());
                }
                Vec::new()
            }
            Stmt::CallOrExpr { by_block, .. } | Stmt::Assert { by_block, .. } => {
                self.captured.insert(stmt.span());
                by_block.iter().collect()
            }
            Stmt::Forall { body, .. } | Stmt::Modify { body, .. } => {
                self.captured.insert(stmt.span());
                body.iter().collect()
            }
            Stmt::Assume { .. }
            | Stmt::Assign { .. }
            | Stmt::AssignSuchThat { .. }
            | Stmt::Print { .. }
            | Stmt::Yield { .. } => {
                self.captured.insert(stmt.span());
                Vec::new()
            }
            Stmt::Block(block) | Stmt::Opaque { body: block, .. } => vec![block],
            Stmt::While { body, .. } | Stmt::For { body, .. } => body.iter().collect(),
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(els) = else_branch {
                    self.note_captured_in(els);
                }
                vec![then_branch]
            }
            Stmt::IfCase { cases, .. } => {
                for (_, _, body, _) in cases {
                    self.note_captured(body);
                }
                Vec::new()
            }
            Stmt::Match { cases, .. } => {
                for case in cases {
                    self.note_captured(&case.body);
                }
                Vec::new()
            }
            Stmt::Calc { lines, .. } => lines.iter().flat_map(|l| &l.hints).collect(),
            // The lowering captures the state after a marked statement itself.
            Stmt::Label { label, .. } if label.name.starts_with('#') => Vec::new(),
            Stmt::Label { stmt, .. } => {
                self.note_captured_in(stmt);
                Vec::new()
            }
            _ => Vec::new(),
        };
        for block in nested {
            self.note_captured(&block.stmts);
        }
    }

    fn hoist(&mut self, stmts: impl IntoIterator<Item = Stmt>) {
        if let Some(top) = self.hoisted.last_mut() {
            top.extend(stmts);
        }
    }

    fn block(&mut self, block: &mut BlockStmt) {
        let stmts = take(&mut block.stmts);
        block.stmts = self.stmts(stmts);
    }

    fn stmts(&mut self, stmts: Vec<Stmt>) -> Vec<Stmt> {
        let mut out = Vec::with_capacity(stmts.len());
        for mut stmt in stmts {
            self.hoisted.push(Vec::new());
            self.stmt(&mut stmt);
            out.extend(self.hoisted.pop().unwrap_or_default());
            out.push(stmt);
        }
        out
    }

    #[allow(clippy::too_many_lines)]
    fn stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Block(block) | Stmt::Opaque { body: block, .. } => self.block(block),
            Stmt::ByProof { stmt, .. } => self.stmt(stmt),
            Stmt::VarDecl { init, .. } => match init {
                Some(VarInit::Assign(rhs)) => self.rhs_list(rhs),
                Some(VarInit::SuchThat { pred, .. }) => self.expr(pred),
                None => {}
            },
            Stmt::Assign { lhs, rhs, .. } => {
                // Dafny rewrites the right-hand side of `:-` before the left-hand sides.
                let is_bind = matches!(
                    rhs.first(),
                    Some(AssignRhs::BindOrReturn(..) | AssignRhs::Expect { .. })
                );
                let (first, rest) = rhs.split_at_mut(usize::from(is_bind));
                self.rhs_list(first);
                for e in lhs {
                    self.remove(e, true);
                }
                self.rhs_list(rest);
            }
            Stmt::CallOrExpr { expr, .. } => {
                self.remove(expr, true);
            }
            Stmt::AssignSuchThat { predicate, .. } => self.expr(predicate),
            Stmt::Return { values, .. } => {
                for value in values {
                    if !matches!(value, Expr::New { .. }) {
                        self.remove(value, false);
                    }
                }
            }
            Stmt::Yield { values, .. } => values.iter_mut().for_each(|v| self.expr(v)),
            Stmt::Print { args, .. } => {
                for arg in args {
                    self.remove(arg, true);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(cond) = cond {
                    self.remove(cond, false);
                }
                self.block(then_branch);
                if let Some(els) = else_branch {
                    let span = els.span();
                    let old = replace(&mut **els, Stmt::New(span));
                    let mut new = self.stmts(vec![old]);
                    **els = match new.pop() {
                        Some(only) if new.is_empty() => only,
                        last => {
                            new.extend(last);
                            Stmt::Block(BlockStmt { stmts: new, span })
                        }
                    };
                }
            }
            Stmt::IfCase { cases, .. } => {
                for (_, guard, body, _) in cases {
                    self.expr(guard);
                    *body = self.stmts(take(body));
                }
            }
            Stmt::Match {
                scrutinee, cases, ..
            } => {
                self.remove(scrutinee, false);
                for case in cases {
                    case.body = self.stmts(take(&mut case.body));
                }
            }
            Stmt::While { cond, body, .. } => {
                let mut again = cond
                    .as_mut()
                    .map_or_else(Vec::new, |c| self.remove(c, false));
                again.retain(|s| !matches!(s, Stmt::VarDecl { .. }));
                if let Some(body) = body {
                    self.block(body);
                    let again = self.stmts(again);
                    body.stmts.extend(again);
                }
            }
            Stmt::For {
                start, end, body, ..
            } => {
                self.remove(start, false);
                if let Some(end) = end {
                    self.remove(end, false);
                }
                if let Some(body) = body {
                    self.block(body);
                }
            }
            Stmt::Calc { lines, .. } => {
                for CalcLine { expr, .. } in &mut *lines {
                    self.expr(expr);
                }
                for hint in lines.iter_mut().flat_map(|l| &mut l.hints) {
                    self.block(hint);
                }
            }
            Stmt::Label {
                label, stmt: inner, ..
            } => {
                self.stmt(inner);
                // Dafny builds these statements again without their labels.
                if !label.name.starts_with('#')
                    && matches!(
                        **inner,
                        Stmt::If { .. } | Stmt::While { .. } | Stmt::Match { .. } | Stmt::Block(_)
                    )
                {
                    let span = inner.span();
                    *stmt = replace(&mut **inner, Stmt::New(span));
                }
            }
            _ => {}
        }
    }

    fn rhs_list(&mut self, rhs: &mut [AssignRhs]) {
        for r in rhs {
            if let AssignRhs::Expr(e)
            | AssignRhs::BindOrReturn(e, _)
            | AssignRhs::Expect { expr: e, .. } = r
                && !matches!(e, Expr::New { .. })
            {
                self.remove(e, true);
            }
        }
    }

    /// Hoist until `expr` has nothing left to hoist. Returns a copy of the new statements, which
    /// a loop executes again at the end of its body.
    fn remove(&mut self, expr: &mut Expr, is_rhs: bool) -> Vec<Stmt> {
        let stmts = self.remove_all(expr, is_rhs);
        self.hoist(stmts.iter().cloned());
        stmts
    }

    fn remove_all(&mut self, expr: &mut Expr, is_rhs: bool) -> Vec<Stmt> {
        let mut new = Vec::new();
        loop {
            self.hoisted.push(Vec::new());
            self.is_rhs = is_rhs;
            self.found = false;
            self.expr(expr);
            let hoisted = self.hoisted.pop().unwrap_or_default();
            if hoisted.is_empty() {
                break;
            }
            new.extend(self.stmts(hoisted));
        }
        new
    }

    fn tmp(&mut self, at: Span) -> Expr {
        let name = format!("#tmp{}", self.next_tmp);
        self.next_tmp += 1;
        Expr::Ident(Ident { name, span: at })
    }

    /// The variables of a hoisted expression have no state of their own.
    fn declare(&mut self, tmp: &Expr) {
        if let Expr::Ident(name) = tmp {
            let decl = var_decl(name.clone(), None, start_of(name.span));
            self.hoist([decl]);
        }
    }

    fn branch(&mut self, kind: &str, tmp: &Expr, value: Expr, at: Span) -> BlockStmt {
        let assign = self.label(kind, assign(tmp.clone(), value, at));
        BlockStmt {
            stmts: vec![assign],
            span: at,
        }
    }

    /// Replace `original` by a variable that an `if` statement sets.
    fn branches(
        &mut self,
        tmp: Expr,
        first: Option<Expr>,
        (guard_vars, cond): (Vec<BoundVar>, Expr),
        then_value: Expr,
        (else_value, else_at): (Expr, Span),
    ) -> Expr {
        let at = tmp.span();
        self.declare(&tmp);
        if let Some(first) = first {
            self.hoist([assign(tmp.clone(), first, at)]);
        }
        let then_at = self.tokens.first(then_value.span());
        let then_branch = self.branch(THEN, &tmp, then_value, then_at);
        let else_branch = self.branch(ELSE, &tmp, else_value, else_at);
        self.hoist([Stmt::If {
            is_binding: !guard_vars.is_empty(),
            guard_vars,
            cond: Some(cond),
            then_branch,
            else_branch: Some(Box::new(Stmt::Block(else_branch))),
            span: start_of(at),
        }]);
        tmp
    }

    /// Rewrite `expr` in place. The first expression that needs a statement is hoisted.
    fn expr(&mut self, expr: &mut Expr) {
        if self.found {
            return;
        }
        let was_rhs = take(&mut self.is_rhs);
        let span = expr.span();
        let start = self.tokens.first(span);
        match expr {
            Expr::If { .. }
            | Expr::StmtExpr { .. }
            | Expr::Match { .. }
            | Expr::Binary {
                op: BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Explies,
                ..
            } => {}
            Expr::Let {
                is_such_that,
                is_bind,
                vars,
                rhs,
                ..
            } => {
                if !*is_bind && (*is_such_that || vars.len() != rhs.len()) {
                    // Dafny also stops looking for other expressions here.
                    self.found = true;
                    return;
                }
            }
            Expr::Call { .. } | Expr::Apply { .. } if !was_rhs => {}
            Expr::Lambda { .. }
            | Expr::SetComprehension {
                kind: CompKind::Set | CompKind::Iset,
                ..
            } => return,
            _ => {
                each_child(expr, &mut |e| self.expr(e));
                return;
            }
        }
        self.found = true;
        let old = replace(expr, Expr::Null(span));
        let tmp = self.tmp(start);
        *expr = self.hoist_expr(old, tmp);
    }

    #[allow(clippy::too_many_lines)]
    fn hoist_expr(&mut self, old: Expr, tmp: Expr) -> Expr {
        let span = old.span();
        match old {
            Expr::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let else_at = self.tokens.first(else_branch.span());
                let cond = (guard_vars, *cond);
                self.branches(tmp, None, cond, *then_branch, (*else_branch, else_at))
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                let (first, second) = match op {
                    BinOp::Explies => (*right, *left),
                    _ => (*left, *right),
                };
                let else_at = self.tokens.last(first.span());
                let mut otherwise = tmp.clone();
                if let Expr::Ident(name) = &mut otherwise {
                    name.span = else_at;
                }
                let mut cond = tmp.clone();
                match op {
                    BinOp::And => {}
                    BinOp::Or => {
                        cond = Expr::Unary {
                            op: UnOp::Not,
                            span: cond.span(),
                            expr: Box::new(cond),
                        }
                    }
                    _ => otherwise = Expr::BoolLit(true, else_at),
                }
                let cond = (Vec::new(), cond);
                self.branches(tmp, Some(first), cond, second, (otherwise, else_at))
            }
            Expr::StmtExpr { stmt, expr, .. } => {
                self.declare(&tmp);
                let at = expr.span();
                let set = assign(tmp.clone(), *expr, at);
                self.hoist([Stmt::Block(BlockStmt {
                    stmts: vec![*stmt, set],
                    span,
                })]);
                tmp
            }
            Expr::Match {
                scrutinee, cases, ..
            } => {
                self.declare(&tmp);
                let mut stmt_cases = Vec::with_capacity(cases.len());
                for case in cases {
                    let at = self.tokens.first(case.body.span());
                    stmt_cases.push(MatchCaseStmt {
                        attrs: Vec::new(),
                        pattern: case.pattern,
                        body: vec![assign(tmp.clone(), case.body, at)],
                        span: self.tokens.first(case.span),
                    });
                }
                self.hoist([Stmt::Match {
                    scrutinee: *scrutinee,
                    cases: stmt_cases,
                    span,
                }]);
                tmp
            }
            Expr::Let {
                vars,
                is_bind,
                rhs,
                body,
                ..
            } => {
                self.declare(&tmp);
                let mut stmts = Vec::with_capacity(vars.len() + 1);
                let mut vars = vars.into_iter();
                for value in rhs {
                    let end = value.span();
                    let value = if is_bind {
                        AssignRhs::BindOrReturn(value, end)
                    } else {
                        AssignRhs::Expr(value)
                    };
                    stmts.push(match vars.next() {
                        Some(var) => var_decl(var.name, Some(value), var.span.merge(end)),
                        None => Stmt::Assign {
                            lhs: Vec::new(),
                            op: end,
                            rhs: vec![value],
                            span: end,
                        },
                    });
                }
                let at = body.span();
                stmts.push(assign(tmp.clone(), *body, at));
                self.hoist([Stmt::Block(BlockStmt { stmts, span })]);
                tmp
            }
            call => {
                self.declare(&tmp);
                self.hoist([assign(tmp.clone(), call, span)]);
                tmp
            }
        }
    }
}

const fn start_of(span: Span) -> Span {
    Span {
        file: span.file,
        start: span.start,
        end: span.start,
    }
}

const fn assert_true(span: Span) -> Stmt {
    Stmt::Assert {
        attrs: Vec::new(),
        label: None,
        expr: Expr::BoolLit(true, span),
        by_block: None,
        span,
    }
}

fn assign(target: Expr, value: Expr, span: Span) -> Stmt {
    Stmt::Assign {
        lhs: vec![target],
        op: span,
        rhs: vec![AssignRhs::Expr(value)],
        span,
    }
}

fn var_decl(name: Ident, init: Option<AssignRhs>, span: Span) -> Stmt {
    Stmt::VarDecl {
        attrs: Vec::new(),
        is_ghost: false,
        vars: vec![BoundVar {
            attrs: Vec::new(),
            span: name.span,
            name,
            ty: None,
            domain: None,
            range: None,
            destruct_path: None,
        }],
        init: init.map(|rhs| VarInit::Assign(vec![rhs])),
        span,
    }
}

/// Call `f` for each direct subexpression, in the order in which Dafny copies them.
#[allow(clippy::too_many_lines)]
fn each_child(expr: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    match expr {
        Expr::Tuple(items, _)
        | Expr::SeqDisplay(items, _)
        | Expr::SetDisplay { elems: items, .. }
        | Expr::MultisetDisplay { elems: items, .. } => items.iter_mut().for_each(f),
        Expr::Ghost(e, _)
        | Expr::Paren(e, _)
        | Expr::Cardinality(e, _)
        | Expr::Allocated(e, _)
        | Expr::Unary { expr: e, .. }
        | Expr::As { expr: e, .. }
        | Expr::Is { expr: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Fresh { expr: e, .. }
        | Expr::Member { receiver: e, .. }
        | Expr::TupleIndex { receiver: e, .. }
        | Expr::NamedArg { value: e, .. } => f(e),
        Expr::SeqComprehension { len, init, .. } => {
            f(len);
            f(init);
        }
        Expr::MapDisplay { entries, .. } => {
            for (key, value) in entries {
                f(key);
                f(value);
            }
        }
        Expr::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            binder_exprs(binders, f);
            for e in [range, term, map_val].into_iter().flatten() {
                f(e);
            }
        }
        Expr::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            binder_exprs(binders, f);
            if let Some(range) = range {
                f(range);
            }
            f(body);
        }
        Expr::Binary { left, right, .. } => {
            f(left);
            f(right);
        }
        Expr::ChainedRel { first, ops, .. } => {
            f(first);
            for (_, e) in ops {
                f(e);
            }
        }
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
            f(callee);
            args.iter_mut().for_each(f);
        }
        Expr::Index {
            receiver, indices, ..
        }
        | Expr::SubseqLengths {
            receiver,
            lengths: indices,
            ..
        } => {
            f(receiver);
            indices.iter_mut().for_each(f);
        }
        Expr::IndexUpdate {
            receiver,
            index,
            value,
            ..
        } => {
            f(receiver);
            f(index);
            f(value);
        }
        Expr::MultiIndexUpdate {
            receiver,
            indices,
            value,
            ..
        } => {
            f(receiver);
            indices.iter_mut().for_each(&mut *f);
            f(value);
        }
        Expr::Slice {
            receiver,
            start,
            end,
            ..
        } => {
            f(receiver);
            for e in [start, end].into_iter().flatten() {
                f(e);
            }
        }
        Expr::DatatypeUpdate {
            receiver, updates, ..
        } => {
            f(receiver);
            for (_, e) in updates {
                f(e);
            }
        }
        Expr::PrefixEq { k, left, right, .. } => {
            f(k);
            f(left);
            f(right);
        }
        Expr::PrefixCall {
            callee, k, args, ..
        } => {
            f(callee);
            f(k);
            args.iter_mut().for_each(f);
        }
        _ => {}
    }
}

fn binder_exprs(binders: &mut [BoundVar], f: &mut dyn FnMut(&mut Expr)) {
    for b in binders {
        for e in [&mut b.domain, &mut b.range].into_iter().flatten() {
            f(e);
        }
    }
}
