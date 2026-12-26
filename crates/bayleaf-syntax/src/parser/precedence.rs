//! The warnings about operands and bodies that are longer than their indentation shows.

use bayleaf_core::{Diagnostic, FileId, SourceFile, SourceMap, Span};

use crate::model::ast::{
    AssignRhs, BinOp, BlockStmt, BoundVar, DecreasesItem, Expr, FrameExpr, PrecedenceWarning,
    Program, QuantKind, SpecClause, Stmt, TopDecl, VarInit,
};
use crate::model::token::{Token, TokenKind};
use crate::parser::expr::expr_span;
use crate::parser::spec::expr_origin;

/// Puts the warnings about unusual indentation in `program`. The warnings of one function or
/// method are in the order of Dafny.
pub fn lint_precedence(program: &mut Program, tokens: &[Token], sources: &SourceMap, file: FileId) {
    lint_precedence_with(program, tokens, sources, file, false);
}

/// Like [`lint_precedence`], optionally skipping `TopDecl::Module` subtrees (libraries).
pub fn lint_precedence_with(
    program: &mut Program,
    tokens: &[Token],
    sources: &SourceMap,
    file: FileId,
    skip_modules: bool,
) {
    let Some(source) = sources.get(file) else {
        return;
    };
    let mut linter = Linter {
        tokens,
        source,
        found: Vec::new(),
        skip_modules,
    };
    linter.decls(&program.decls);
    program.precedence_warnings = linter.found;
}

/// The smallest column of the visited expressions, if an enclosing expression needs it.
type Margin<'m> = Option<&'m mut u32>;

struct Linter<'a> {
    tokens: &'a [Token],
    source: &'a SourceFile,
    found: Vec<PrecedenceWarning>,
    skip_modules: bool,
}

impl Linter<'_> {
    fn decls(&mut self, decls: &[TopDecl]) {
        for decl in decls {
            match decl {
                TopDecl::Module(d) if !self.skip_modules => self.decls(&d.decls),
                TopDecl::Class(d) => self.decls(&d.members),
                TopDecl::Trait(d) => self.decls(&d.members),
                TopDecl::Datatype(d) => self.decls(&d.members),
                TopDecl::Newtype(d) => self.decls(&d.members),
                TopDecl::TypeDecl(d) => self.decls(&d.members),
                TopDecl::Function(d) => {
                    self.contract(&d.specs);
                    d.body.iter().for_each(|e| self.expr(e, None));
                }
                TopDecl::Method(d) => {
                    self.contract(&d.specs);
                    d.body.iter().for_each(|b| self.block(b, None));
                }
                _ => {}
            }
        }
    }

    fn contract(&mut self, specs: &[SpecClause]) {
        for step in 0..5 {
            for spec in specs {
                let of_step = match spec {
                    SpecClause::Ensures { .. } => 0,
                    SpecClause::Requires { .. } => 1,
                    SpecClause::Reads { .. } => 2,
                    SpecClause::Modifies { .. } => 3,
                    _ => 4,
                };
                if step == of_step {
                    self.spec(spec, None);
                }
            }
        }
    }

    fn spec(&mut self, spec: &SpecClause, margin: Margin) {
        match spec {
            SpecClause::Requires { expr, .. }
            | SpecClause::Ensures { expr, .. }
            | SpecClause::Invariant { expr, .. } => self.expr(expr, margin),
            SpecClause::Reads { frames, .. } | SpecClause::Modifies { frames, .. } => {
                self.frames(frames, margin);
            }
            SpecClause::Decreases { items, .. } => {
                let items = items.iter().filter_map(|item| match item {
                    DecreasesItem::Expr(e) => Some(e),
                    DecreasesItem::Star(_) => None,
                });
                self.exprs(items, margin);
            }
        }
    }

    /// The clauses of a loop: the invariants, the measure and the frame.
    fn loop_specs(&mut self, specs: &[SpecClause], mut margin: Margin) {
        for step in 0..3 {
            for spec in specs {
                let of_step = match spec {
                    SpecClause::Decreases { .. } => 1,
                    SpecClause::Modifies { .. } | SpecClause::Reads { .. } => 2,
                    _ => 0,
                };
                if step == of_step {
                    self.spec(spec, margin.as_deref_mut());
                }
            }
        }
    }

    fn frames(&mut self, frames: &[FrameExpr], margin: Margin) {
        let frames = frames.iter().filter_map(|frame| match frame {
            FrameExpr::Expr(e) => Some(e),
            FrameExpr::Star(_) | FrameExpr::StarStar(_) | FrameExpr::Backtick(_) => None,
        });
        self.exprs(frames, margin);
    }

    fn exprs<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>, mut margin: Margin) {
        for e in exprs {
            self.expr(e, margin.as_deref_mut());
        }
    }

    /// Visits expressions that brackets or keywords separate from the enclosing expression.
    fn independent<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) {
        self.exprs(exprs, None);
    }

    fn block(&mut self, block: &BlockStmt, margin: Margin) {
        self.stmts(&block.stmts, margin);
    }

    fn stmts(&mut self, stmts: &[Stmt], mut margin: Margin) {
        for stmt in stmts {
            self.stmt(stmt, margin.as_deref_mut());
        }
    }

    fn guard(&mut self, vars: &[BoundVar], cond: &Expr, margin: Margin) {
        if vars.is_empty() {
            self.expr(cond, margin);
            return;
        }
        // For Dafny `x :| P` is the quantifier `exists x :: P`, with the position of `:|`.
        let start = expr_span(cond).start;
        let next = (self.tokens).partition_point(|token| token.span.start < start);
        let before = self.tokens.iter().take(next).rev();
        let origin = (before.take_while(|token| token.kind != TokenKind::Semi))
            .find(|token| token.kind == TokenKind::ColonBar)
            .map_or_else(|| expr_span(cond), |token| token.span);
        self.quantifier(origin, cond, "body of exists", margin);
    }

    fn quantifier(&mut self, origin: Span, body: &Expr, what: &str, margin: Margin) {
        self.note_column(self.column(origin), margin);
        let start = self.start_token(body);
        let limit = if self.line(origin) == self.line(start) {
            self.column(origin) + 1
        } else {
            self.column(start)
        };
        self.right_part(origin, body, limit, what);
    }

    #[allow(clippy::too_many_lines)]
    fn stmt(&mut self, stmt: &Stmt, mut margin: Margin) {
        match stmt {
            Stmt::Block(block) => self.block(block, margin.as_deref_mut()),
            Stmt::VarDecl { init, .. } => match init {
                Some(VarInit::Assign(rhs)) => self.right_sides(rhs, margin.as_deref_mut()),
                Some(VarInit::SuchThat { pred, .. }) => self.expr(pred, margin.as_deref_mut()),
                None => {}
            },
            Stmt::Assign { lhs, rhs, .. } => {
                if !has_elephant(rhs) {
                    self.exprs(lhs, margin.as_deref_mut());
                    self.right_sides(rhs, margin.as_deref_mut());
                }
            }
            Stmt::AssignSuchThat { lhs, predicate, .. } => {
                self.exprs(lhs, margin.as_deref_mut());
                self.expr(predicate, margin.as_deref_mut());
            }
            Stmt::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(cond) = cond {
                    self.guard(guard_vars, cond, margin.as_deref_mut());
                }
                self.block(then_branch, margin.as_deref_mut());
                if let Some(s) = else_branch {
                    self.stmt(s, margin.as_deref_mut());
                }
            }
            Stmt::IfCase { cases, .. } => {
                for (vars, cond, ..) in cases {
                    self.guard(vars, cond, margin.as_deref_mut());
                }
                for (_, _, body, _) in cases {
                    self.stmts(body, margin.as_deref_mut());
                }
            }
            Stmt::While {
                cond, specs, body, ..
            } => {
                self.loop_specs(specs, margin.as_deref_mut());
                self.exprs(cond, margin.as_deref_mut());
                if let Some(b) = body {
                    self.block(b, margin.as_deref_mut());
                }
            }
            Stmt::For {
                start,
                end,
                specs,
                body,
                ..
            } => {
                self.loop_specs(specs, margin.as_deref_mut());
                self.expr(start, margin.as_deref_mut());
                self.exprs(end.as_deref(), margin.as_deref_mut());
                if let Some(b) = body {
                    self.block(b, margin.as_deref_mut());
                }
            }
            Stmt::Match {
                scrutinee, cases, ..
            } => {
                self.expr(scrutinee, margin.as_deref_mut());
                for case in cases {
                    self.stmts(&case.body, margin.as_deref_mut());
                }
            }
            Stmt::CallOrExpr { expr, by_block, .. } | Stmt::Assert { expr, by_block, .. } => {
                self.expr(expr, margin.as_deref_mut());
                if let Some(b) = by_block {
                    self.block(b, margin.as_deref_mut());
                }
            }
            Stmt::Assume { expr, .. } => self.expr(expr, margin.as_deref_mut()),
            Stmt::Expect {
                expr,
                msg,
                by_block,
                ..
            } => {
                self.expr(expr, margin.as_deref_mut());
                self.exprs(msg, margin.as_deref_mut());
                if let Some(b) = by_block {
                    self.block(b, margin.as_deref_mut());
                }
            }
            Stmt::Calc { lines, .. } => {
                self.exprs(lines.iter().map(|line| &line.expr), margin.as_deref_mut());
                let hints = lines.iter().flat_map(|line| &line.hints);
                for hint in hints {
                    self.block(hint, margin.as_deref_mut());
                }
            }
            Stmt::Forall {
                range,
                ensures,
                body,
                ..
            } => {
                self.exprs(ensures.iter().map(|(_, e)| e), margin.as_deref_mut());
                self.exprs(range, margin.as_deref_mut());
                if let Some(b) = body {
                    self.block(b, margin.as_deref_mut());
                }
            }
            Stmt::Return { values, .. } | Stmt::Yield { values, .. } => {
                self.exprs(values, margin);
            }
            Stmt::Print { args, .. } => self.exprs(args, margin),
            Stmt::ByProof { stmt, proof } => {
                self.stmt(stmt, margin.as_deref_mut());
                self.block(proof, margin);
            }
            Stmt::Label { stmt, .. } => self.stmt(stmt, margin),
            Stmt::Modify { frames, body, .. } => {
                self.frames(frames, margin.as_deref_mut());
                if let Some(b) = body {
                    self.block(b, margin.as_deref_mut());
                }
            }
            Stmt::Opaque { specs, body, .. } => {
                for spec in specs {
                    self.spec(spec, margin.as_deref_mut());
                }
                self.block(body, margin);
            }
            Stmt::Reveal { .. }
            | Stmt::Hide { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::New(_)
            | Stmt::Skeleton(_) => {}
        }
    }

    fn right_sides(&mut self, rhs: &[AssignRhs], mut margin: Margin) {
        // Dafny does not look at the code that it makes for `:-`.
        if has_elephant(rhs) {
            return;
        }
        for rhs in rhs {
            match rhs {
                AssignRhs::Expr(e) => self.expr(e, margin.as_deref_mut()),
                // Dafny does not look at the arguments of a constructor.
                AssignRhs::New {
                    dims,
                    init,
                    ctor: None,
                    ..
                } if !dims.is_empty() || matches!(init, Some(Expr::SeqDisplay(..))) => {
                    self.exprs(dims, margin.as_deref_mut());
                    self.exprs(init, margin.as_deref_mut());
                }
                _ => {}
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn expr(&mut self, expr: &Expr, mut margin: Margin) {
        if let Expr::Let { is_bind: true, .. } = expr {
            return;
        }
        if margin.is_some() {
            // The brackets of these expressions are not part of the enclosing layout.
            let position = match expr {
                Expr::DatatypeUpdate { .. }
                | Expr::Index { .. }
                | Expr::IndexUpdate { .. }
                | Expr::MultiIndexUpdate { .. }
                | Expr::Slice { .. }
                | Expr::SubseqLengths { .. }
                | Expr::PrefixEq { .. } => expr_span(expr),
                _ => expr_origin(self.tokens, expr),
            };
            self.note_column(self.column(position), margin.as_deref_mut());
        }
        match expr {
            Expr::Binary {
                op, left, right, ..
            } => match op {
                BinOp::Implies => self.implication(expr, left, right, "==>"),
                BinOp::Explies => self.implication(expr, right, left, "<=="),
                BinOp::Equiv => self.implication(expr, left, right, "<==>"),
                _ => {
                    self.expr(left, margin.as_deref_mut());
                    self.expr(right, margin.as_deref_mut());
                }
            },
            Expr::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                self.guard(guard_vars, cond, None);
                self.expr(then_branch, None);
                let limit = self.column(self.start_token(else_branch));
                let what = "else branch of if-then-else";
                self.right_part(self.first_token(*span), else_branch, limit, what);
            }
            Expr::Quantifier {
                kind,
                binders,
                range,
                body,
                span,
                ..
            } => {
                self.binder_ranges(binders, None);
                self.independent(range.as_deref());
                let what = match kind {
                    QuantKind::Forall => "body of forall",
                    QuantKind::Exists => "body of exists",
                };
                self.quantifier(self.first_token(*span), body, what, None);
            }
            Expr::Let {
                rhs, body, span, ..
            } => {
                self.independent(rhs);
                let limit = self.column(self.start_token(body));
                let what = "body of let-expression";
                self.right_part(self.first_token(*span), body, limit, what);
            }
            Expr::Match {
                scrutinee,
                cases,
                span,
            } => {
                self.expr(scrutinee, None);
                let last = cases.last().map(|case| &case.body);
                // With braces, the last case ends before the expression.
                let is_open = |body: &Expr| expr_span(body).end == span.end;
                let open_case = last.filter(|body| is_open(body));
                let closed = cases.len() - usize::from(open_case.is_some());
                self.independent(cases.iter().take(closed).map(|case| &case.body));
                if let Some(body) = open_case {
                    let start = self.start_token(body);
                    self.right_part(start, body, self.column(start), "case expression");
                }
            }
            Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
                self.expr(callee, margin.as_deref_mut());
                self.independent(args);
            }
            Expr::PrefixCall {
                callee, k, args, ..
            } => {
                self.expr(callee, margin);
                self.independent([&**k]);
                self.independent(args);
            }
            Expr::Old { expr, .. } | Expr::Fresh { expr, .. } => self.expr(expr, None),
            Expr::Unchanged { frames, .. } => self.frames(frames, None),
            Expr::SeqDisplay(elems, _)
            | Expr::SetDisplay { elems, .. }
            | Expr::MultisetDisplay { elems, .. } => self.independent(elems),
            Expr::MapDisplay { entries, .. } => {
                self.independent(entries.iter().flat_map(|(key, value)| [key, value]));
            }
            Expr::DatatypeUpdate {
                receiver, updates, ..
            } => {
                self.expr(receiver, margin.as_deref_mut());
                self.independent(updates.iter().map(|(_, value)| value));
            }
            Expr::Index {
                receiver, indices, ..
            }
            | Expr::SubseqLengths {
                receiver,
                lengths: indices,
                ..
            } => {
                self.expr(receiver, margin.as_deref_mut());
                self.independent(indices);
            }
            Expr::IndexUpdate {
                receiver,
                index,
                value,
                ..
            } => {
                self.expr(receiver, margin.as_deref_mut());
                self.independent([&**index, &**value]);
            }
            Expr::MultiIndexUpdate {
                receiver,
                indices,
                value,
                ..
            } => {
                self.expr(receiver, margin.as_deref_mut());
                self.independent(indices);
                self.expr(value, None);
            }
            Expr::Slice {
                receiver,
                start,
                end,
                ..
            } => {
                self.expr(receiver, margin.as_deref_mut());
                self.independent(start.as_deref().into_iter().chain(end.as_deref()));
            }
            Expr::PrefixEq { k, left, right, .. } => {
                self.expr(k, None);
                self.expr(left, margin.as_deref_mut());
                self.expr(right, margin.as_deref_mut());
            }
            Expr::ChainedRel { first, ops, .. } => {
                self.expr(first, margin.as_deref_mut());
                self.exprs(ops.iter().map(|(_, e)| e), margin.as_deref_mut());
            }
            Expr::SeqComprehension { len, init, .. } => {
                self.expr(len, margin.as_deref_mut());
                self.expr(init, margin.as_deref_mut());
            }
            Expr::SetComprehension {
                binders,
                range,
                term,
                map_val,
                ..
            } => {
                self.binder_ranges(binders, margin.as_deref_mut());
                let parts = [range, term, map_val];
                self.exprs(
                    parts.into_iter().filter_map(|e| e.as_deref()),
                    margin.as_deref_mut(),
                );
            }
            Expr::Lambda { specs, body, .. } => {
                self.expr(body, margin.as_deref_mut());
                for spec in specs {
                    self.spec(spec, margin.as_deref_mut());
                }
            }
            Expr::StmtExpr { stmt, expr, .. } => {
                self.expr(expr, margin.as_deref_mut());
                self.stmt(stmt, margin.as_deref_mut());
            }
            Expr::Tuple(elems, _) => self.exprs(elems, margin.as_deref_mut()),
            Expr::Ghost(e, _)
            | Expr::Paren(e, _)
            | Expr::Cardinality(e, _)
            | Expr::Allocated(e, _)
            | Expr::Unary { expr: e, .. }
            | Expr::Approximate(e, _)
            | Expr::As { expr: e, .. }
            | Expr::Is { expr: e, .. }
            | Expr::Member { receiver: e, .. }
            | Expr::TupleIndex { receiver: e, .. }
            | Expr::NamedArg { value: e, .. } => self.expr(e, margin.as_deref_mut()),
            Expr::MemLoc {
                receiver, indices, ..
            } => {
                self.exprs(receiver.as_deref(), margin.as_deref_mut());
                self.exprs(indices, margin);
            }
            _ => {}
        }
    }

    fn binder_ranges(&mut self, binders: &[BoundVar], margin: Margin) {
        let ranges = (binders.iter()).flat_map(|var| var.domain.iter().chain(&var.range));
        self.exprs(ranges, margin);
    }

    fn implication(&mut self, expr: &Expr, left: &Expr, right: &Expr, op: &str) {
        let origin = expr_origin(self.tokens, expr);
        let (left_start, right_start) = (self.start_token(left), self.start_token(right));
        let line = self.line(origin);
        if matches!(left, Expr::Paren(..)) || self.line(left_start) == line {
            self.expr(left, None);
        } else {
            let limit = if self.line(right_start) == line {
                self.column(origin)
            } else {
                self.column(left_start)
            };
            let mut smallest = limit;
            self.expr(left, Some(&mut smallest));
            if smallest < limit {
                let what = format!("left-hand operand of {op}");
                self.report(origin, &what, "starts", left_start, false);
            }
        }
        let what = format!("right-hand operand of {op}");
        self.right_part(origin, right, self.column(right_start), &what);
    }

    /// Visits a part that goes on to the right as far as possible.
    fn right_part(&mut self, origin: Span, part: &Expr, limit: u32, what: &str) {
        if matches!(part, Expr::Paren(..)) {
            self.expr(part, None);
            return;
        }
        let mut smallest = limit;
        self.expr(part, Some(&mut smallest));
        if smallest < limit {
            let end = expr_span(part).end;
            let next = (self.tokens).partition_point(|token| token.span.start < end);
            let last = next.checked_sub(1).and_then(|at| self.tokens.get(at));
            let last = last.map_or(origin, |token| token.span);
            self.report(origin, what, "ends", last, true);
        }
    }

    fn report(&mut self, origin: Span, what: &str, verb: &str, at: Span, is_right: bool) {
        let (line, column) = (self.line(at), self.column(at));
        let message = format!(
            "unusual indentation in {what} (which {verb} at line {line}, column {column}); do you perhaps need parentheses?"
        );
        self.found.push(PrecedenceWarning {
            warning: Diagnostic::warning(origin, message),
            is_right,
        });
    }

    /// The first token of an operand or body, which can start with `&&` or `||`.
    fn start_token(&self, part: &Expr) -> Span {
        let start = expr_span(part);
        let first = (self.tokens).partition_point(|token| token.span.start < start.start);
        let before = first.checked_sub(1).and_then(|at| self.tokens.get(at));
        before
            .filter(|token| matches!(token.kind, TokenKind::AndAnd | TokenKind::OrOr))
            .map_or_else(|| self.first_token(start), |token| token.span)
    }

    fn first_token(&self, span: Span) -> Span {
        let first = (self.tokens).partition_point(|token| token.span.start < span.start);
        self.tokens.get(first).map_or(span, |token| token.span)
    }

    #[allow(clippy::unused_self)]
    fn note_column(&self, column: u32, margin: Margin) {
        if let Some(smallest) = margin {
            *smallest = column.min(*smallest);
        }
    }

    fn line(&self, at: Span) -> u32 {
        self.source.line_col(at.start).line
    }

    fn column(&self, at: Span) -> u32 {
        self.source.line_col(at.start).col_one_based
    }
}

fn has_elephant(rhs: &[AssignRhs]) -> bool {
    let is_elephant =
        |rhs: &AssignRhs| matches!(rhs, AssignRhs::BindOrReturn(..) | AssignRhs::Expect { .. });
    rhs.iter().any(is_elephant)
}
