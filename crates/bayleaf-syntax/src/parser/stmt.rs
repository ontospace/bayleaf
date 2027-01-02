use bayleaf_core::Span;

use crate::model::ast::{
    AssignRhs, BinOp, BlockStmt, BoundVar, CalcLine, DestructStep, ExpectKind, Expr, ForDir,
    FrameExpr, MatchCaseStmt, Pattern, QuantKind, SpecClause, Stmt, UnOp, VarInit,
};
use crate::model::token::TokenKind;
use crate::parser::expr::{QuantifierDomain, expr_span, frame_span};
use crate::parser::recover::{may_follow_stmt, starts_expr, starts_ident, starts_stmt};
use crate::parser::spec::SpecContext;
use crate::parser::{Parser, is_ident_like, is_ident_or_int};

const REFINEMENT_DEPRECATED: &str = "the ... refinement feature in statements is deprecated";

type CaseBranch = (Vec<BoundVar>, Expr, Vec<Stmt>, Span);

/// The left-hand sides of a `var`, flattened into the variables that they declare.
#[derive(Default)]
pub(crate) struct CasePatterns {
    pub(crate) vars: Vec<BoundVar>,
    /// Positions of the top-level patterns that are not plain variables.
    pub(crate) pattern_spans: Vec<Span>,
    pub(crate) first_comma: Option<Span>,
}

impl Parser<'_> {
    pub(crate) fn parse_block_stmt(&mut self) -> BlockStmt {
        self.parse_block(false)
    }

    /// The body of a constructor, which a `new;` may divide into two parts.
    pub(crate) fn parse_divided_block_stmt(&mut self) -> BlockStmt {
        self.parse_block(true)
    }

    fn parse_block(&mut self, allow_new: bool) -> BlockStmt {
        let start = self.expect(&TokenKind::LBrace);
        let mut stmts = self.parse_stmts();
        if allow_new && self.at(&TokenKind::KwNew) {
            let new_tok = self.advance().span;
            let end = self.expect(&TokenKind::Semi);
            stmts.push(Stmt::New(new_tok.merge(end)));
            stmts.extend(self.parse_stmts());
        }
        let end = self.expect(&TokenKind::RBrace);
        BlockStmt {
            stmts,
            span: start.merge(end),
        }
    }

    fn parse_stmts(&mut self) -> Vec<Stmt> {
        let mut stmts = Vec::new();
        while starts_stmt(self.peek_kind(0)) {
            stmts.push(self.parse_stmt());
        }
        stmts
    }

    pub(crate) fn parse_optional_block(&mut self) -> Option<BlockStmt> {
        self.at(&TokenKind::LBrace).then(|| self.parse_block_stmt())
    }

    pub(crate) fn parse_stmt(&mut self) -> Stmt {
        if !self.enter_depth() {
            return empty_stmt(self.la_span());
        }
        let stmt = self.parse_stmt_inner();
        self.leave_depth();
        stmt
    }

    fn parse_stmt_inner(&mut self) -> Stmt {
        self.sync("OneStmt", starts_stmt);
        match self.peek_kind(0) {
            TokenKind::LBrace => Stmt::Block(self.parse_block_stmt()),
            TokenKind::KwOpaque => self.parse_opaque_stmt(),
            _ if self.at_reveal_or_hide_stmt() => self.parse_reveal_or_hide_stmt(),
            TokenKind::KwGhost | TokenKind::KwVar => self.parse_var_decl_stmt(),
            TokenKind::KwReturn => self.parse_return_stmt(),
            TokenKind::KwYield => self.parse_yield_stmt(),
            TokenKind::KwIf => self.parse_if_stmt(),
            TokenKind::KwWhile => self.parse_while_stmt(),
            TokenKind::KwFor => self.parse_for_stmt(),
            TokenKind::KwAssert => self.parse_assert_stmt(),
            TokenKind::KwAssume => self.parse_assume_stmt(),
            TokenKind::KwBreak | TokenKind::KwContinue => self.parse_break_or_continue_stmt(),
            TokenKind::KwCalc => self.parse_calc_stmt(),
            TokenKind::KwExpect => self.parse_expect_stmt(),
            TokenKind::KwForall => self.parse_forall_stmt(),
            TokenKind::KwLabel => self.parse_labeled_stmt(),
            TokenKind::KwMatch => self.parse_match_stmt(),
            TokenKind::KwModify => self.parse_modify_stmt(),
            TokenKind::KwPrint => self.parse_print_stmt(),
            TokenKind::Ellipsis => {
                let start = self.advance().span;
                self.expect(&TokenKind::Semi);
                self.deprecated(self.prev_span(), REFINEMENT_DEPRECATED);
                Stmt::Skeleton(start)
            }
            kind if starts_stmt(kind) => self.parse_assign_or_call_stmt(),
            _ => {
                self.invalid("OneStmt");
                empty_stmt(self.la_span())
            }
        }
    }

    /// Dafny's `IsReveal`. `hide` can also be the name of a variable or a method, so it starts
    /// a statement only in front of `*` or an identifier.
    fn at_reveal_or_hide_stmt(&self) -> bool {
        match self.peek_kind(0) {
            TokenKind::KwReveal => true,
            TokenKind::Ident(name) if name == "hide" => match self.peek_kind(1) {
                TokenKind::Star | TokenKind::KwTo => true,
                TokenKind::Ident(next) => {
                    is_ident_like(self.peek_kind(1)) && !matches!(next.as_str(), "hide" | "older")
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn eat_ellipsis(&mut self) -> bool {
        if !self.at(&TokenKind::Ellipsis) {
            return false;
        }
        let sp = self.advance().span;
        self.deprecated(sp, REFINEMENT_DEPRECATED);
        true
    }

    fn parse_return_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // return
        self.parse_unused_attributes();
        let values = self.parse_return_values();
        let end = self.expect(&TokenKind::Semi);
        Stmt::Return {
            values,
            span: start.merge(end),
        }
    }

    fn parse_yield_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // yield
        let values = self.parse_return_values();
        let end = self.expect(&TokenKind::Semi);
        Stmt::Yield {
            values,
            span: start.merge(end),
        }
    }

    fn parse_return_values(&mut self) -> Vec<Expr> {
        let mut values = Vec::new();
        if !self.at_rhs() {
            return values;
        }
        loop {
            values.push(match self.parse_rhs() {
                AssignRhs::New {
                    attrs,
                    ty,
                    ctor,
                    dims,
                    init,
                    span,
                    assign_span,
                } => Expr::New {
                    attrs,
                    ty,
                    ctor,
                    dims,
                    init: init.map(Box::new),
                    span,
                    assign_span,
                },
                AssignRhs::Havoc(sp) => Expr::Wildcard(sp),
                AssignRhs::Expr(expr)
                | AssignRhs::BindOrReturn(expr, _)
                | AssignRhs::Expect { expr, .. } => expr,
            });
            if !self.eat(&TokenKind::Comma) {
                return values;
            }
        }
    }

    fn parse_break_or_continue_stmt(&mut self) -> Stmt {
        let start = self.la_span();
        let mut is_continue = self.advance().kind == TokenKind::KwContinue;
        let mut count = 1_usize;
        let mut label = None;
        if is_continue {
            self.parse_unused_attributes();
        }
        if is_ident_or_int(self.peek_kind(0)) || starts_ident(self.peek_kind(0)) {
            label = Some(self.parse_declared_ident_or_int());
        } else if !is_continue {
            while self.eat(&TokenKind::KwBreak) {
                count += 1;
            }
            if self.eat(&TokenKind::KwContinue) {
                count += 1;
                is_continue = true;
            }
            if count == 1 && !self.at(&TokenKind::Semi) {
                self.invalid("BreakOrContinueStmt");
            }
        }
        self.sync("BreakOrContinueStmt", |k| *k == TokenKind::Semi);
        let end = self.expect(&TokenKind::Semi);
        let span = start.merge(end);
        if is_continue {
            Stmt::Continue { label, count, span }
        } else {
            Stmt::Break { label, count, span }
        }
    }

    fn parse_labeled_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // label
        let label = self.parse_declared_ident_or_int();
        self.expect(&TokenKind::Colon);
        // A label may stand at the end of a block.
        let stmt = if starts_stmt(self.peek_kind(0)) {
            self.parse_stmt()
        } else {
            if !may_follow_stmt(self.peek_kind(0)) {
                self.invalid("LabeledStmt");
            }
            empty_stmt(self.prev_span())
        };
        Stmt::Label {
            label,
            stmt: Box::new(stmt),
            span: start.merge(self.prev_span()),
        }
    }

    fn parse_modify_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // modify
        let attrs = self.parse_attributes();
        let mut frames = Vec::new();
        if self.eat_ellipsis() {
            frames.push(FrameExpr::Expr(Expr::Wildcard(self.prev_span())));
        } else if self.at_expr() || self.at(&TokenKind::Backtick) {
            frames.push(self.parse_frame(false, true));
            while self.eat(&TokenKind::Comma) {
                frames.push(self.parse_frame(false, true));
            }
        } else {
            self.invalid("ModifyStmt");
        }
        let body = if self.at(&TokenKind::LBrace) {
            let brace = self.la_span();
            let body = self.parse_block_stmt();
            self.deprecated(
                brace,
                "the modify statement with a block statement is deprecated",
            );
            Some(body)
        } else {
            if !self.eat(&TokenKind::Semi) {
                self.invalid("ModifyStmt");
            }
            None
        };
        Stmt::Modify {
            attrs,
            frames,
            body,
            span: start.merge(self.prev_span()),
        }
    }

    fn parse_print_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // print
        let mut args = vec![self.parse_expr_with(false, true)];
        while self.eat(&TokenKind::Comma) {
            args.push(self.parse_expr_with(false, true));
        }
        let end = self.expect(&TokenKind::Semi);
        Stmt::Print {
            args,
            span: start.merge(end),
        }
    }

    fn at_rhs(&self) -> bool {
        self.at(&TokenKind::Star) || self.at_expr()
    }

    /// `Rhs`: `new ...`, `*`, or an expression, with attributes.
    fn parse_rhs(&mut self) -> AssignRhs {
        let rhs = if self.at(&TokenKind::KwNew) {
            let parts = self.parse_new_parts();
            AssignRhs::New {
                attrs: parts.attrs,
                ty: parts.ty,
                ctor: parts.ctor,
                dims: parts.dims,
                init: parts.init,
                span: parts.span,
                assign_span: parts.assign_span,
            }
        } else if self.at(&TokenKind::Star) {
            AssignRhs::Havoc(self.advance().span)
        } else if self.at_expr() {
            AssignRhs::Expr(self.parse_expr_with(false, true))
        } else {
            self.invalid("Rhs");
            AssignRhs::Expr(Expr::Wildcard(self.la_span()))
        };
        self.parse_unused_attributes();
        rhs
    }

    fn parse_rhs_list(&mut self) -> Vec<AssignRhs> {
        let mut rhs = vec![self.parse_rhs()];
        while self.eat(&TokenKind::Comma) {
            rhs.push(self.parse_rhs());
        }
        rhs
    }

    /// The right-hand sides after `:-`.
    /// The values after `:-`, which is the previous token.
    fn parse_elephant_rhs_list(&mut self) -> Vec<AssignRhs> {
        let op_span = self.prev_span();
        let start = self.la_span();
        let kind = match self.peek_kind(0) {
            TokenKind::KwAssert => Some(ExpectKind::Assert),
            TokenKind::KwAssume => Some(ExpectKind::Assume),
            TokenKind::KwExpect => Some(ExpectKind::Expect),
            _ => None,
        };
        let first = if let Some(kind) = kind {
            self.advance();
            let attrs = self.parse_attributes();
            let expr = self.parse_expr_with(false, false);
            let span = start.merge(self.prev_span());
            self.reported_tokens.record_range(span, start);
            AssignRhs::Expect {
                attrs,
                kind,
                expr,
                msg: None,
                op_span,
                span,
            }
        } else {
            AssignRhs::BindOrReturn(self.parse_expr_with(false, false), op_span)
        };
        self.parse_unused_attributes();
        let mut rhs = vec![first];
        while self.eat(&TokenKind::Comma) {
            rhs.push(match self.parse_rhs() {
                AssignRhs::Expr(expr) => AssignRhs::BindOrReturn(expr, op_span),
                other => other,
            });
        }
        rhs
    }

    /// `"by" Block | ";"`
    fn parse_by_or_semi(&mut self, production: &str) -> Option<BlockStmt> {
        if self.eat(&TokenKind::KwBy) {
            return Some(self.parse_block_stmt());
        }
        if !self.eat(&TokenKind::Semi) {
            self.invalid(production);
        }
        None
    }

    /// `[ "assume" { attribute } ] Expression`, after `:|`.
    fn parse_such_that(&mut self) -> (Option<Span>, Vec<crate::model::ast::Attribute>, Expr) {
        let assume = self.eat(&TokenKind::KwAssume).then(|| self.prev_span());
        let attrs = if assume.is_some() {
            self.parse_attributes()
        } else {
            Vec::new()
        };
        (assume, attrs, self.parse_expr_with(false, true))
    }

    fn parse_var_decl_stmt(&mut self) -> Stmt {
        let start = self.la_span();
        let is_ghost = self.eat(&TokenKind::KwGhost);
        self.expect(&TokenKind::KwVar);
        let at_pattern = self.at(&TokenKind::LParen)
            || (is_ident_like(self.peek_kind(0)) && *self.peek_kind(1) == TokenKind::LParen);
        if at_pattern {
            return self.parse_var_decl_pattern(start, is_ghost);
        }

        let mut attrs = self.parse_attributes();
        let mut vars = vec![self.parse_ident_type_optional()];
        while self.eat(&TokenKind::Comma) {
            let var_attrs = self.parse_attributes();
            let mut var = self.parse_ident_type_optional();
            var.attrs = var_attrs;
            vars.push(var);
        }
        let op = self.current().span;
        let mut init = match self.peek_kind(0) {
            TokenKind::ColonEq => {
                self.advance();
                Some(VarInit::Assign(self.parse_rhs_list()))
            }
            TokenKind::Eq => {
                let sp = self.advance().span;
                self.sem_err(
                    sp,
                    "a local variable should be initialized using ':=', ':-', or ':|', not '='",
                );
                Some(VarInit::Assign(self.parse_rhs_list()))
            }
            TokenKind::ColonBar | TokenKind::LBraceColon => {
                attrs.extend(self.parse_attributes());
                self.expect(&TokenKind::ColonBar);
                let op = self.prev_span();
                let (assume, attrs, pred) = self.parse_such_that();
                Some(VarInit::SuchThat {
                    op,
                    attrs,
                    assume,
                    pred: Box::new(pred),
                    op_span: op,
                })
            }
            TokenKind::ColonMinus => {
                self.advance();
                Some(VarInit::Assign(self.parse_elephant_rhs_list()))
            }
            _ => None,
        };
        self.sync("VarDeclStatement", |k| {
            matches!(k, TokenKind::KwBy | TokenKind::Semi)
        });
        let proof = self.parse_by_or_semi("VarDeclStatement");
        if let Some(VarInit::Assign(rhs)) = &mut init {
            extend_op_span(rhs, self.prev_span());
        }
        if let Some(VarInit::SuchThat { op_span, .. }) = &mut init {
            *op_span = op_span.merge(self.prev_span());
        }
        let span = start.merge(self.prev_span());
        if let Some(VarInit::SuchThat { op_span, .. }) = &init {
            self.reported_tokens.record(span, *op_span);
        }
        self.assign_ops.insert(span, op);
        let stmt = Stmt::VarDecl {
            attrs,
            is_ghost,
            vars,
            init,
            span,
        };
        with_proof(stmt, proof)
    }

    /// `var (a, b) := e;` or `var Ctor(a, b) := e;`
    fn parse_var_decl_pattern(&mut self, start: Span, is_ghost: bool) -> Stmt {
        let mut lhs = CasePatterns::default();
        self.parse_case_pattern(0, None, &mut lhs);
        if matches!(
            self.peek_kind(0),
            TokenKind::ColonBar | TokenKind::LBraceColon
        ) {
            self.parse_unused_attributes();
            self.expect(&TokenKind::ColonBar);
            for sp in lhs.pattern_spans {
                self.sem_err(
                    sp,
                    "LHS of assign-such-that expression must be variables, not general patterns",
                );
            }
        } else if !self.eat(&TokenKind::ColonEq) {
            self.invalid("VarDeclStatement");
        }
        let rhs = self.parse_expr_with(false, true);
        let end = self.expect(&TokenKind::Semi);
        Stmt::VarDecl {
            attrs: Vec::new(),
            is_ghost,
            vars: lhs.vars,
            init: Some(VarInit::Assign(vec![AssignRhs::Expr(rhs)])),
            span: start.merge(end),
        }
    }

    /// `AssignStatement`: an assignment, or a call.
    fn parse_assign_or_call_stmt(&mut self) -> Stmt {
        const PRODUCTION: &str = "AssignStatement";
        let start = self.la_span();
        if self.eat(&TokenKind::ColonMinus) {
            let rhs = self.parse_elephant_rhs_list();
            let proof = self.parse_by_or_semi(PRODUCTION);
            let stmt = Stmt::Assign {
                lhs: Vec::new(),
                op: start,
                rhs,
                span: start.merge(self.prev_span()),
            };
            return with_proof(stmt, proof);
        }

        let first = self.parse_lhs();
        if self.at(&TokenKind::Colon) {
            let end = self.advance().span;
            self.sem_err(
                start.merge(end),
                "invalid statement beginning here (is a 'label' keyword missing? or a 'const' or 'var' keyword?)",
            );
            return empty_stmt(start.merge(end));
        }
        if !matches!(
            self.peek_kind(0),
            TokenKind::Comma | TokenKind::ColonEq | TokenKind::ColonBar | TokenKind::ColonMinus
        ) {
            return self.finish_call_stmt(first, start);
        }

        let mut lhs = vec![first];
        while self.eat(&TokenKind::Comma) {
            lhs.push(self.parse_lhs());
        }
        if self.eat(&TokenKind::ColonBar) {
            let op = self.prev_span();
            let (assume, attrs, predicate) = self.parse_such_that();
            let proof = self.parse_by_or_semi(PRODUCTION);
            let span = start.merge(self.prev_span());
            self.reported_tokens.record(span, op);
            let stmt = Stmt::AssignSuchThat {
                lhs,
                op,
                attrs,
                assume,
                predicate,
                op_span: op,
                span: start.merge(self.prev_span()),
            };
            return with_proof(stmt, proof);
        }
        let op = self.la_span();
        let mut rhs = if self.eat(&TokenKind::ColonEq) {
            self.parse_rhs_list()
        } else if self.eat(&TokenKind::ColonMinus) {
            self.parse_elephant_rhs_list()
        } else {
            self.invalid(PRODUCTION);
            Vec::new()
        };
        let proof = self.parse_by_or_semi(PRODUCTION);
        extend_op_span(&mut rhs, self.prev_span());
        let span = start.merge(self.prev_span());
        self.reported_tokens.record(span, op);
        self.assign_ops.insert(span, op);
        let stmt = Stmt::Assign { lhs, op, rhs, span };
        with_proof(stmt, proof)
    }

    fn finish_call_stmt(&mut self, expr: Expr, start: Span) -> Stmt {
        let has_attrs = self.at(&TokenKind::LBraceColon);
        self.parse_unused_attributes();
        let mut by_block = None;
        if has_attrs || matches!(self.peek_kind(0), TokenKind::KwBy | TokenKind::Semi) {
            by_block = self.parse_by_or_semi("AssignStatement");
        } else if may_follow_stmt(self.peek_kind(0)) {
            self.sem_err(
                start.merge(self.prev_span()),
                "missing semicolon at end of statement",
            );
        } else {
            self.invalid("AssignStatement");
        }
        Stmt::CallOrExpr {
            expr,
            by_block,
            span: start.merge(self.prev_span()),
        }
    }

    /// Dafny's `IsAlternative`: `case`, or `{` in front of `case`.
    fn at_alternative_block(&self) -> bool {
        self.at(&TokenKind::KwCase)
            || (self.at(&TokenKind::LBrace) && matches!(self.peek_kind(1), TokenKind::KwCase))
    }

    fn parse_if_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // if
        self.parse_unused_attributes();
        if self.at_alternative_block() {
            let cases = self.parse_alternative_block(true);
            return Stmt::IfCase {
                cases,
                span: start.merge(self.prev_span()),
            };
        }

        let is_binding = self.at_binding_guard();
        let mut guard_vars = Vec::new();
        let cond = if is_binding {
            let (vars, guard) = self.parse_binding_guard(true);
            guard_vars = vars;
            Some(guard)
        } else if self.eat_ellipsis() {
            Some(Expr::Wildcard(self.prev_span()))
        } else {
            self.parse_guard("IfStmt")
        };
        let then_branch = self.parse_block_stmt();
        let saved_chain = self.chain;
        let else_branch = self.eat(&TokenKind::KwElse).then(|| {
            Box::new(if self.at(&TokenKind::KwIf) && self.enter_chain() {
                self.parse_if_stmt()
            } else {
                if self.at(&TokenKind::LBraceColon) || self.at(&TokenKind::LBrace) {
                    self.parse_unused_attributes();
                } else {
                    self.invalid("IfStmt");
                }
                Stmt::Block(self.parse_block_stmt())
            })
        });
        self.chain = saved_chain;
        Stmt::If {
            is_binding,
            guard_vars,
            cond,
            then_branch,
            else_branch,
            span: start.merge(self.prev_span()),
        }
    }

    /// `Guard`: `*` or `(*)`, which give `None`, or an expression.
    fn parse_guard(&mut self, production: &str) -> Option<Expr> {
        if self.eat(&TokenKind::Star) {
            return None;
        }
        if self.at(&TokenKind::LParen) && matches!(self.peek_kind(1), TokenKind::Star) {
            self.advance();
            self.advance();
            self.expect(&TokenKind::RParen);
            return None;
        }
        if !self.at_expr() {
            self.invalid(production);
            return None;
        }
        Some(self.parse_expr_with(true, true))
    }

    /// Dafny's `IsBindingGuard`: decide from the token after the first variable.
    pub(crate) fn at_binding_guard(&self) -> bool {
        is_ident_like(self.peek_kind(0))
            && matches!(
                self.peek_kind(1),
                TokenKind::Colon | TokenKind::Comma | TokenKind::ColonBar | TokenKind::LBraceColon
            )
    }

    /// `x: T, y: U :| Expression`. The span of the last variable includes the `:|`, where Dafny puts
    /// the guard.
    pub(crate) fn parse_binding_guard(&mut self, allow_lambda: bool) -> (Vec<BoundVar>, Expr) {
        let mut vars = vec![self.parse_ident_type_optional()];
        while self.eat(&TokenKind::Comma) {
            vars.push(self.parse_ident_type_optional());
        }
        self.parse_unused_attributes();
        self.expect(&TokenKind::ColonBar);
        let op_span = self.prev_span();
        if let Some(last) = vars.last_mut() {
            last.span = last.span.merge(op_span);
        }
        (vars, self.parse_expr_with(true, allow_lambda))
    }

    /// `AlternativeBlock`: `case` branches, with or without braces around them.
    fn parse_alternative_block(&mut self, allow_binding_guards: bool) -> Vec<CaseBranch> {
        let braced = self.eat(&TokenKind::LBrace);
        if !braced && !self.at(&TokenKind::KwCase) {
            self.invalid("AlternativeBlock");
        }
        let mut cases = Vec::new();
        while self.at(&TokenKind::KwCase) {
            let start = self.advance().span;
            self.parse_unused_attributes();
            let (guard_vars, guard) = if allow_binding_guards && self.at_binding_guard() {
                self.parse_binding_guard(false)
            } else {
                (Vec::new(), self.parse_expr_with(true, false))
            };
            self.expect(&TokenKind::FatArrow);
            let body = self.parse_case_body("AlternativeBlockCase");
            cases.push((guard_vars, guard, body, start.merge(self.prev_span())));
        }
        if braced {
            self.expect(&TokenKind::RBrace);
        }
        cases
    }

    /// The statements after the `=>` of a `case`.
    fn parse_case_body(&mut self, production: &str) -> Vec<Stmt> {
        let mut body = Vec::new();
        self.sync(production, may_follow_stmt);
        while !self.at_eof() && !matches!(self.peek_kind(0), TokenKind::RBrace | TokenKind::KwCase)
        {
            body.push(self.parse_stmt());
            self.sync(production, may_follow_stmt);
        }
        body
    }

    fn parse_while_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // while
        self.parse_unused_attributes();
        let at_loop_spec = matches!(
            self.peek_kind(0),
            TokenKind::KwInvariant | TokenKind::KwDecreases | TokenKind::KwModifies
        );
        if at_loop_spec || self.at_alternative_block() {
            let specs = self.parse_spec_clauses(SpecContext::Loop);
            let cases = self.parse_alternative_block(false);
            return desugar_while_cases(specs, cases, start.merge(self.prev_span()));
        }
        let mut is_template = self.eat_ellipsis();
        let cond = if is_template {
            Some(Expr::Wildcard(self.prev_span()))
        } else {
            self.parse_guard("WhileStmt")
        };
        let specs = self.parse_spec_clauses(SpecContext::Loop);
        let mut body = self.parse_optional_block();
        if body.is_none() {
            if self.eat_ellipsis() {
                is_template = true;
                body = Some(BlockStmt {
                    stmts: vec![Stmt::Skeleton(start)],
                    span: self.prev_span(),
                });
            } else {
                self.check_omitted_body("WhileStmt");
            }
        }
        if is_template
            && let Some(at) = specs.iter().find_map(|s| match s {
                SpecClause::Modifies { frames, .. } => frames.first().map(frame_span),
                _ => None,
            })
        {
            self.sem_err(at, "'modifies' clauses are not allowed on refining loops");
        }
        let span = start.merge(self.prev_span());
        self.reported_tokens.record_range(span, start);
        Stmt::While {
            cond,
            specs,
            body,
            span,
        }
    }

    /// A loop without a body is valid only in front of a token that can follow a statement.
    fn check_omitted_body(&mut self, production: &str) {
        if !may_follow_stmt(self.peek_kind(0)) {
            self.invalid(production);
        }
    }

    fn parse_for_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // for
        let attrs = self.parse_attributes();
        let mut var = self.parse_ident_type_optional();
        var.attrs = attrs;
        self.expect(&TokenKind::ColonEq);
        let range_start = self.parse_expr_with(false, false);
        let mut dir = ForDir::To;
        match self.peek_kind(0) {
            TokenKind::KwTo => {
                self.advance();
            }
            TokenKind::Ident(name) if is_ident_like(self.peek_kind(0)) => {
                if name == "downto" {
                    dir = ForDir::Downto;
                    self.advance();
                } else {
                    let sp = self.advance().span;
                    self.sem_err(sp, "Expected 'to' or 'downto'");
                }
            }
            _ => self.syn_err("ident expected"),
        }
        let range_end = if self.eat(&TokenKind::Star) {
            None
        } else if self.at_expr() {
            Some(self.parse_expr_with(false, false))
        } else {
            self.invalid("ForLoopStmt");
            None
        };
        let specs = self.parse_spec_clauses(SpecContext::Loop);
        let body = self.parse_optional_block();
        if body.is_none() {
            self.check_omitted_body("ForLoopStmt");
        }
        Stmt::For {
            var: Box::new(var),
            start: Box::new(range_start),
            dir,
            end: range_end.map(Box::new),
            specs,
            body,
            span: start.merge(self.prev_span()),
        }
    }

    fn parse_match_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // match
        self.parse_unused_attributes();
        let scrutinee = self.parse_expr_with(true, true);
        let braced = self.eat(&TokenKind::LBrace);
        let mut cases = Vec::new();
        while self.at(&TokenKind::KwCase) {
            let c_start = self.advance().span;
            let attrs = self.parse_attributes();
            let pattern = self.parse_pattern();
            self.expect(&TokenKind::FatArrow);
            let body = self.parse_case_body("CaseStmt");
            cases.push(MatchCaseStmt {
                attrs,
                pattern,
                body,
                span: c_start.merge(self.prev_span()),
            });
        }
        if braced {
            self.expect(&TokenKind::RBrace);
        } else if cases.is_empty() && !may_follow_stmt(self.peek_kind(0)) {
            self.invalid("MatchStmt");
        }
        Stmt::Match {
            scrutinee,
            cases,
            span: start.merge(self.prev_span()),
        }
    }

    pub(crate) fn parse_assert_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // assert
        let attrs = self.parse_attributes();
        let mut label = None;
        let mut by_block = None;
        let expr = if self.eat_ellipsis() {
            let expr = Expr::Wildcard(self.prev_span());
            self.expect(&TokenKind::Semi);
            expr
        } else if self.at_expr() {
            label = self.try_parse_colon_label();
            let expr = self.parse_expr_with(false, true);
            if self.eat(&TokenKind::KwBy) {
                by_block = Some(self.parse_block_stmt());
            } else if self.eat(&TokenKind::Semi) {
                // The usual end.
            } else if !starts_expr(self.peek_kind(0)) && !may_follow_stmt(self.peek_kind(0)) {
                self.invalid("AssertStmt");
            } else {
                self.sem_err(
                    self.prev_span(),
                    "expected either 'by' or a semicolon following the assert expression",
                );
            }
            expr
        } else {
            self.invalid("AssertStmt");
            Expr::Wildcard(start)
        };
        let span = start.merge(self.prev_span());
        self.reported_tokens.record_range(span, start);
        Stmt::Assert {
            attrs,
            label,
            expr,
            by_block,
            span,
        }
    }

    /// `...` or an expression, as the condition of an `assume` or `expect` statement.
    fn parse_condition(&mut self, production: &str, allow_lambda: bool) -> Expr {
        if self.eat_ellipsis() {
            Expr::Wildcard(self.prev_span())
        } else if self.at_expr() {
            self.parse_expr_with(false, allow_lambda)
        } else {
            self.invalid(production);
            Expr::Wildcard(self.la_span())
        }
    }

    pub(crate) fn parse_assume_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // assume
        let attrs = self.parse_attributes();
        let expr = self.parse_condition("AssumeStmt", false);
        let end = self.expect(&TokenKind::Semi);
        Stmt::Assume {
            attrs,
            expr,
            span: start.merge(end),
        }
    }

    pub(crate) fn parse_expect_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // expect
        let attrs = self.parse_attributes();
        let expr = self.parse_condition("ExpectStmt", true);
        let msg = self
            .eat(&TokenKind::Comma)
            .then(|| self.parse_expr_with(false, true));
        let end = self.expect(&TokenKind::Semi);
        Stmt::Expect {
            attrs,
            expr,
            msg,
            by_block: None,
            span: start.merge(end),
        }
    }

    pub(crate) fn parse_reveal_or_hide_stmt(&mut self) -> Stmt {
        let start = self.la_span();
        let is_hide = self.advance().kind != TokenKind::KwReveal;
        let mut targets = Vec::new();
        if self.eat(&TokenKind::Star) {
            targets.push(Expr::Wildcard(start));
        } else if self.at_expr() {
            targets.push(self.parse_expr_with(false, true));
            while self.eat(&TokenKind::Comma) {
                targets.push(self.parse_expr_with(false, true));
            }
        } else {
            self.invalid("RevealStmt");
        }
        let range = start.merge(self.prev_span());
        let end = self.expect(&TokenKind::Semi);
        let span = start.merge(end);
        self.reported_tokens.record_range(span, range);
        if is_hide {
            Stmt::Hide { targets, span }
        } else {
            Stmt::Reveal { targets, span }
        }
    }

    pub(crate) fn parse_calc_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // calc
        self.parse_unused_attributes();
        let op_span = self.la_span();
        let (op, op_k) = self.parse_calc_op();
        // The operator between the first line and the current one.
        let mut result = CalcOp::Binary(BinOp::Eq);
        if let Some(op) = &op {
            let main = CalcOp::new(op, op_k.is_some());
            if main.compose(main).is_some() {
                result = main;
            } else {
                self.sem_err(
                    op_span,
                    "the main operator of a calculation must be transitive",
                );
            }
        }
        self.expect(&TokenKind::LBrace);
        let mut lines = Vec::new();
        let mut dangling = None;
        while self.at_expr() {
            let expr = self.parse_expr_with(false, true);
            self.expect(&TokenKind::Semi);
            let op_span = self.la_span();
            let (line_op, line_op_k) = self.parse_calc_op();
            dangling = None;
            if let Some(op) = &line_op {
                match result.compose(CalcOp::new(op, line_op_k.is_some())) {
                    Some(next) => {
                        result = next;
                        dangling = Some(op_span);
                    }
                    None => {
                        self.sem_err(op_span, "this operator cannot continue this calculation");
                    }
                }
            }
            let mut hints = Vec::new();
            loop {
                if self.at(&TokenKind::LBrace) {
                    hints.push(self.parse_block_stmt());
                } else if self.at(&TokenKind::KwCalc) {
                    let sub = self.parse_calc_stmt();
                    hints.push(BlockStmt {
                        span: sub.span(),
                        stmts: vec![sub],
                    });
                } else {
                    break;
                }
            }
            if !hints.is_empty() {
                dangling = None;
            }
            self.report_at_parenthesis(&expr);
            lines.push(CalcLine {
                expr,
                op: line_op,
                op_k: line_op_k,
                hints,
            });
        }
        let end = self.expect(&TokenKind::RBrace);
        if let Some(sp) = dangling {
            self.sem_err(sp, "a calculation cannot end with an operator");
        }
        Stmt::Calc {
            op,
            op_k,
            lines,
            span: start.merge(end),
        }
    }

    fn parse_calc_op(&mut self) -> (Option<String>, Option<Expr>) {
        let op = match self.peek_kind(0) {
            TokenKind::EqEq => "==",
            TokenKind::Neq => "!=",
            TokenKind::Lt => "<",
            TokenKind::Le => "<=",
            TokenKind::Gt => ">",
            TokenKind::Ge => ">=",
            TokenKind::Implies => "==>",
            TokenKind::Explies => "<==",
            TokenKind::Equiv => "<==>",
            _ => return (None, None),
        };
        self.advance();
        let mut op_k = None;
        if op == "==" && self.eat(&TokenKind::Hash) {
            self.expect(&TokenKind::LBracket);
            op_k = Some(self.parse_expr_with(true, true));
            self.expect(&TokenKind::RBracket);
        }
        (Some(op.to_owned()), op_k)
    }

    fn parse_forall_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // forall
        let mut domain = None;
        if self.at(&TokenKind::LParen) {
            let sp = self.advance().span;
            self.deprecated(
                sp,
                "parentheses around the forall-statement bound variables are deprecated and not needed",
            );
            if starts_ident(self.peek_kind(0)) {
                domain = Some(self.parse_full_domain());
            }
            self.expect(&TokenKind::RParen);
        } else if is_ident_like(self.peek_kind(0)) {
            domain = Some(self.parse_full_domain());
        } else if !self.at(&TokenKind::KwEnsures) && !may_follow_stmt(self.peek_kind(0)) {
            self.invalid("ForallStmt");
        }
        let domain = domain.unwrap_or_else(|| {
            self.deprecated(
                start,
                "a forall statement with no bound variables is deprecated; use an 'assert by' statement instead",
            );
            QuantifierDomain {
                binders: Vec::new(),
                attrs: Vec::new(),
                range: None,
            }
        });
        self.parse_forall_ensures_and_body(start, domain)
    }

    /// The `ensures` clauses and the body of a `forall` statement.
    pub(crate) fn parse_forall_ensures_and_body(
        &mut self,
        start: Span,
        domain: QuantifierDomain,
    ) -> Stmt {
        let ensures = self
            .parse_spec_clauses(SpecContext::ForallStmt)
            .into_iter()
            .filter_map(|clause| match clause {
                SpecClause::Ensures { attrs, expr, .. } => Some((attrs, expr)),
                _ => None,
            })
            .collect();
        let body = self.parse_optional_block();
        Stmt::Forall {
            attrs: domain.attrs,
            binders: domain.binders,
            range: domain.range,
            ensures,
            body,
            span: start.merge(self.prev_span()),
        }
    }

    fn parse_opaque_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // opaque
        let specs = self.parse_spec_clauses(SpecContext::OpaqueBlock);
        let body = self.parse_block_stmt();
        Stmt::Opaque {
            specs,
            span: start.merge(body.span),
            body,
        }
    }

    /// `x [ ":" Type ]`, where `_` is a permitted name.
    pub(crate) fn parse_ident_type_optional(&mut self) -> BoundVar {
        let name = self.parse_ident();
        self.check_declared_ident(&name, true);
        let ty = self.eat(&TokenKind::Colon).then(|| self.parse_type());
        BoundVar {
            attrs: Vec::new(),
            span: name.span.merge(self.prev_span()),
            name,
            ty,
            domain: None,
            range: None,
            destruct_path: None,
        }
    }

    /// `CasePattern { "," CasePattern }`
    pub(crate) fn parse_case_patterns(&mut self) -> CasePatterns {
        let mut out = CasePatterns::default();
        let mut index = 0_usize;
        loop {
            self.parse_case_pattern(index, None, &mut out);
            if !self.at(&TokenKind::Comma) {
                return out;
            }
            let sp = self.advance().span;
            out.first_comma.get_or_insert(sp);
            index += 1;
        }
    }

    /// One pattern of right-hand side `index`. `path` leads to it from the whole pattern, and
    /// is `None` at the top level.
    fn parse_case_pattern(
        &mut self,
        index: usize,
        path: Option<&[DestructStep]>,
        out: &mut CasePatterns,
    ) {
        let start = self.la_span();
        let has_ctor = is_ident_like(self.peek_kind(0)) && *self.peek_kind(1) == TokenKind::LParen;
        if !has_ctor && !self.at(&TokenKind::LParen) {
            if !starts_ident(self.peek_kind(0)) {
                self.invalid("CasePattern");
                return;
            }
            let mut var = self.parse_ident_type_optional();
            var.destruct_path = path.map(|p| (index, p.to_vec()));
            out.vars.push(var);
            return;
        }
        let ctor = has_ctor.then(|| self.parse_ident().name);
        if path.is_none() {
            out.pattern_spans.push(start);
        }
        self.advance(); // (
        if self.at(&TokenKind::LParen) || starts_ident(self.peek_kind(0)) {
            let mut arg = 0_usize;
            loop {
                let mut arg_path = path.unwrap_or_default().to_vec();
                arg_path.push((ctor.clone(), arg));
                self.parse_case_pattern(index, Some(&arg_path), out);
                arg += 1;
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen);
    }

    /// `ExtendedPattern`: `[ "|" ] pattern { "|" pattern }`
    pub(crate) fn parse_pattern(&mut self) -> Pattern {
        self.eat(&TokenKind::Pipe);
        let start = self.la_span();
        if !self.enter_depth() {
            return Pattern::Wildcard(start);
        }
        let mut pat = self.parse_single_pattern();
        while self.eat(&TokenKind::Pipe) {
            let right = self.parse_single_pattern();
            let span = start.merge(self.prev_span());
            self.reported_tokens.record_range(span, start);
            pat = Pattern::Or {
                left: Box::new(pat),
                right: Box::new(right),
                span,
            };
        }
        self.leave_depth();
        pat
    }

    /// `[ pattern { "," pattern } ] ")"`
    fn parse_pattern_args(&mut self) -> Vec<Pattern> {
        let mut args = Vec::new();
        if !self.at(&TokenKind::RParen) {
            args.push(self.parse_pattern());
            while self.eat(&TokenKind::Comma) {
                args.push(self.parse_pattern());
            }
        }
        self.expect(&TokenKind::RParen);
        args
    }

    fn parse_single_pattern(&mut self) -> Pattern {
        let start = self.la_span();
        if self.eat(&TokenKind::LParen) {
            let elems = self.parse_pattern_args();
            return Pattern::Tuple {
                elems,
                span: start.merge(self.prev_span()),
            };
        }
        if is_ident_like(self.peek_kind(0)) && *self.peek_kind(1) == TokenKind::LParen {
            let ctor = self.parse_ident();
            self.advance(); // (
            let args = self.parse_pattern_args();
            return Pattern::Ctor {
                path: vec![ctor],
                args,
                has_parens: true,
                span: start.merge(self.prev_span()),
            };
        }
        if self.eat(&TokenKind::Minus) {
            let is_number = matches!(
                self.peek_kind(0),
                TokenKind::IntLit(_) | TokenKind::RealLit(_) | TokenKind::Dot
            );
            let Some(literal) = is_number.then(|| self.try_parse_literal()).flatten() else {
                self.invalid("PossiblyNegatedLiteralExpr");
                return Pattern::Wildcard(start);
            };
            let span = start.merge(expr_span(&literal));
            return Pattern::Lit(Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(literal),
                span,
            });
        }
        if let Some(literal) = self.try_parse_literal() {
            return Pattern::Lit(literal);
        }
        if !starts_ident(self.peek_kind(0)) {
            self.invalid("SingleExtendedPattern");
            return Pattern::Wildcard(start);
        }
        let var = self.parse_ident_type_optional();
        let inner = if var.name.name == "_" {
            Pattern::Wildcard(var.name.span)
        } else {
            Pattern::Ident(var.name)
        };
        match var.ty {
            Some(ty) => Pattern::Typed {
                inner: Box::new(inner),
                ty,
                span: var.span,
            },
            None => inner,
        }
    }
}

/// What stands in for a statement that has a syntax error.
const fn empty_stmt(span: Span) -> Stmt {
    Stmt::Block(BlockStmt {
        stmts: Vec::new(),
        span,
    })
}

fn with_proof(stmt: Stmt, proof: Option<BlockStmt>) -> Stmt {
    match proof {
        Some(proof) => Stmt::ByProof {
            stmt: Box::new(stmt),
            proof,
        },
        None => stmt,
    }
}

/// An operator between the lines of a calculation.
#[derive(Clone, Copy)]
enum CalcOp {
    Binary(BinOp),
    /// `==#[k]`
    PrefixEq,
}

impl CalcOp {
    fn new(op: &str, has_bound: bool) -> Self {
        if has_bound {
            return Self::PrefixEq;
        }
        Self::Binary(match op {
            "!=" => BinOp::Neq,
            "<" => BinOp::Lt,
            "<=" => BinOp::Le,
            ">" => BinOp::Gt,
            ">=" => BinOp::Ge,
            "==>" => BinOp::Implies,
            "<==" => BinOp::Explies,
            "<==>" => BinOp::Equiv,
            _ => BinOp::Eq,
        })
    }

    /// The operator `op` such that `a self b` and `b other c` give `a op c`.
    fn compose(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Binary(a), Self::Binary(b)) => {
                if subsumes(a, b) {
                    Some(self)
                } else {
                    subsumes(b, a).then_some(other)
                }
            }
            (Self::PrefixEq, Self::PrefixEq | Self::Binary(BinOp::Eq))
            | (Self::Binary(BinOp::Eq), Self::PrefixEq) => Some(Self::PrefixEq),
            _ => None,
        }
    }
}

/// Does composing `a` with `b`, in either order, give `a`?
fn subsumes(a: BinOp, b: BinOp) -> bool {
    if a == BinOp::Neq || b == BinOp::Neq {
        return b == BinOp::Eq;
    }
    a == b
        || b == BinOp::Eq
        || matches!(
            (a, b),
            (BinOp::Implies | BinOp::Explies | BinOp::Eq, BinOp::Equiv)
                | (BinOp::Lt, BinOp::Le)
                | (BinOp::Gt, BinOp::Ge)
        )
}

/// Dafny underlines a statement from its operator to its end.
fn extend_op_span(rhs: &mut [AssignRhs], end: Span) {
    if let Some(AssignRhs::BindOrReturn(_, op_span) | AssignRhs::Expect { op_span, .. }) =
        rhs.first_mut()
    {
        *op_span = op_span.merge(end);
    }
}

fn desugar_while_cases(specs: Vec<SpecClause>, cases: Vec<CaseBranch>, span: Span) -> Stmt {
    let cond = cases
        .iter()
        .map(|(guard_vars, guard, _, c_span)| {
            if guard_vars.is_empty() {
                guard.clone()
            } else {
                Expr::Quantifier {
                    kind: QuantKind::Exists,
                    attrs: Vec::new(),
                    binders: guard_vars.clone(),
                    range: None,
                    body: Box::new(guard.clone()),
                    span: *c_span,
                }
            }
        })
        .reduce(|left, right| Expr::Binary {
            op: BinOp::Or,
            left: Box::new(left),
            right: Box::new(right),
            span,
        })
        .unwrap_or(Expr::BoolLit(false, span));
    let if_case = Stmt::IfCase { cases, span };
    Stmt::While {
        cond: Some(cond),
        specs,
        body: Some(BlockStmt {
            stmts: vec![if_case],
            span,
        }),
        span,
    }
}
